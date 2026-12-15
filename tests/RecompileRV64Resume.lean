import AxiomProofs.RecompileRV64Resume

open Recompile Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Schedule
open Recompile.RV64.Adaptive.Schedule.Resume

namespace RecompileRV64ResumeTests

private def prices : Tariff := ⟨⟨4,10,2,8,2,5⟩, 2,3,4,1,5,3,1,6⟩
private def q := fixture 7
private def add (t : Bool) (xs : List Request) : List Command :=
  xs.map (fun x => .arrive (t,x))

private def tick : List Command := [.grant 1 0, .poll]

private def a := [fixture 2147483648, q, fixture 6, fixture 2147483647]
private def b := [fixture 0, fixture 4294967295]
private def late (v : Bool) := (List.range 7).map (fun i => fixture (BitVec.ofNat 32 (8+i))) ++
  [{fixture 1 with veto := v}]

private def select (auto : Bool) (p : Policy) : List Command :=
  if auto then [.configure (encode p) false] else []

private def opening (auto : Bool) :=
  add false a ++ add true b ++ [.grant 0 2] ++ select auto .favorA ++ [.poll] ++ tick ++ tick

private def scenario (auto v : Bool) : List Command :=
  opening auto ++ add true (late v) ++ [.grant 0 1] ++ select auto .favorB ++
    [.poll] ++ (List.replicate 12 tick).flatten

#guard
  let (s,rs) := replay {} (opening true)
  s.calls == 0 && s.checks == 0 && !s.drained && s.selector.ready &&
    s.slot == .third && s.a.length == 3 && s.b.length == 1 &&
    (rs.flatMap Receipt.jobs).map Prod.fst == [false,true]

private def refused (r : Receipt) : Bool := match r with
  | .refused => true
  | _ => false

private def paused (r : Receipt) : Bool := match r with
  | .suspended => true
  | _ => false

private def full := (replay {} (add false (List.replicate 32 q) ++ [.grant 32 32])).1
#guard full.a.length == 32 && full.calls == 32 && full.checks == 32
#guard [Command.arrive (true,q), .grant 1 0, .grant 0 1, .grant 255 255].all fun c =>
  let (s,r) := advance full c
  refused r && s.calls == 32 && s.checks == 32 && s.a.length == 32 && s.b.isEmpty
#guard [{q with source := 0 :: original}, {q with offer := some (0 :: target,1)}].all fun x =>
  refused (advance {} (.arrive (false,x))).2
#guard (advance {calls := 1} .poll).1.calls == 1
#guard paused (advance {a := [q]} .poll).2 && !(advance {a := [q]} .poll).1.drained

-- Rejection and veto each consume a check. A zero balance cannot validate
-- even if checkCredit in the queued request is true.
private def rejected := replay {} (add false [q,q,q] ++ [.grant 3 2,
  .configure ⟨2,3,1⟩ false, .configure (encode .favorA) true,
  .configure (encode .favorA) false, .poll, .poll, .poll])
#guard rejected.1.checks == 0 && rejected.1.control == {} &&
  rejected.2.flatMap Receipt.events == [.rejected,.added,.rolledBack,.exhausted] &&
  (rejected.2.map Receipt.spent).sum == 2 &&
  (rejected.2.flatMap Receipt.reports).map (·.work) == [.skip,.skip,.skip]

private def controls := replay {} (add false [q,{q with checkCredit := false},
  {q with veto := true}, {q with live := true},
  {q with offer := some (RV64.emit ⟨8,rfl⟩ .single,1)}, {q with fuel := 1},
  {q with source := original.dropLast}] ++ [.grant 7 1] ++ List.replicate 7 .poll)
#guard controls.1.checks == 0 && controls.1.drained &&
  (controls.2.flatMap Receipt.reports).map (·.work) ==
    [.skip,.skip,.check,.skip,.skip,.skip,.skip] &&
  (controls.2.flatMap Receipt.reports).map (·.rollback) ==
    [false,false,true,false,false,false,false]
#guard project false (controls.2.flatMap Receipt.outputs) ==
  [some (0,0,0),some (0,0,0),some (0,0,0),some (0,7,0),some (0,0,0),none,none]

-- Both queues are pending initially and still pending just before refill.
-- Stop counting for a task after its final occurrence.
private def peak (js : List Job) : Nat := Id.run do
  let mut worst := 0
  for t in [false,true] do
    let mut gap := 0
    for j in js do
      if j.1 == t then
        worst := max worst gap
        gap := 0
      else gap := gap + 1
  return worst

private def resetRotation (cs : List Command) : List Job := Id.run do
  let mut s : Machine := {}
  let mut js := []
  for c in cs do
    let (next,r) := advance {s with slot := .first} c
    s := next
    js := js ++ r.jobs
  return js

#guard peak (resetRotation (scenario false false)) == 4

private def compareRow (fixed : Option Policy) (v : Bool) : IO (List Nat) := do
  let auto := fixed.isNone
  let init : Machine := {control := {running := fixed.getD .equal}}
  let cs := scenario auto v
  let (s,rs) := replay init cs
  let js := rs.flatMap Receipt.jobs
  let logs := rs.flatMap Receipt.reports
  let out := rs.flatMap Receipt.outputs
  unless s.drained && s.calls == 0 && s.checks == (if auto then 0 else 2) &&
      s.selector.count == (if v then 0 else 2) && rs.length == cs.length &&
      (rs.filter paused).length == 2 && !(rs.any refused) &&
      (rs.map Receipt.grantCalls).sum == js.length &&
      (rs.map Receipt.grantChecks).sum == s.checks + (rs.map Receipt.spent).sum &&
      rs.flatMap Receipt.events == (if auto then [.added,.enabled,.added,.enabled] else []) do
    throw (IO.userError "budget, suspension or activation")
  unless js.length == 14 && logs.length == 14 && out.length == 14 && peak js ≤ 3 &&
      (logs.map (·.rollback)) == List.replicate 13 false ++ [v] &&
      (logs.filter (·.work == .check)).length == 1 &&
      (logs.filter (·.work == .reuse)).length == 12 &&
      words logs == (if v then 16 else 15) do
    throw (IO.userError "service, validation or veto")
  for t in [false,true] do
    let xs := if t then b ++ late v else a
    let oracle : List Result := xs.map fun x => some (if x.input.toInt < 7 then 1 else 0,0,0)
    unless (project t js).map (·.input) == xs.map (·.input) && project t out == oracle &&
        alerts (project t out) == some (if t then 3 else 2) do
      throw (IO.userError "FIFO or signed count")
  let some (code,k) := RV64.recompile original false 2 | throw (IO.userError "lift")
  unless code == target && k == 1 do throw (IO.userError "target")
  for j in js, r in logs do
    let x := j.2
    let y : Int := if x.input.toInt < 7 then 1 else 0
    let some (.inl (.ok (.int z))) := AxiomVM.runEncoded 3 6 [.int x.input.toInt] mask.bits
      | throw (IO.userError "VM")
    unless eligible x && z == y && reference x == some (RV64.word y,7,0) &&
        (x.veto || RV64.exec code k (RV64.word x.input.toInt) x.scratch ==
          some (RV64.word y,100,0)) &&
        r.result == some (RV64.word y, if r.next.ready then 100 else 7,0) do
      throw (IO.userError "block or VM mismatch")
  let sched := scheduler prices rs
  let pair := sched + prices.calls.baseline (js.map Prod.snd)
  let compact := if v then [] else [sched + prices.calls.validation + js.length * prices.calls.wordCost]
  let row := [peak js, switches none js, sched, pair, total prices rs] ++ compact
  IO.println s!"{repr fixed} veto={v} {row}"
  return row

def run : IO Unit := do
  IO.println "rotation veto [peak, changes, scheduler, pair, selector, compact if eligible]"
  let mut rows := []
  for v in [false,true] do
    for p in [some Policy.equal, some .favorA, some .favorB, none] do
      rows := rows ++ [← compareRow p v]
  unless rows == [[1,7,116,396,330,264], [3,3,100,380,314,248],
                  [3,7,116,396,330,264], [3,7,142,422,356,290],
                  [1,7,116,396,345], [3,3,100,380,329],
                  [3,7,116,396,345], [3,7,142,422,371]] do
    throw (IO.userError "cost or peer wait regression")

end RecompileRV64ResumeTests

def main : IO Unit := RecompileRV64ResumeTests.run
