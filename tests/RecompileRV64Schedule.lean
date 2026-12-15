import AxiomProofs.RecompileRV64Schedule

open Recompile Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Schedule

namespace RecompileRV64ScheduleTests

private def prices : Tariff := ⟨⟨4,10,2,8,2,5⟩, 2,3,4,1,5,3,1,6⟩
private def q := fixture 7
private def staged := (transition {} .favorA (.add ⟨1,3,1⟩ true)).1
private def active := (transition staged .favorA (.enable false)).1
private def disabled := (transition active .favorA .disable).1

#guard staged == ⟨.equal, some .favorA⟩ && active == ⟨.favorA, some .favorA⟩
#guard disabled == staged && transition disabled .favorA (.enable false) == (active,.enabled)
#guard transition active .favorA .revert == ({},.reverted)
#guard transition {} .favorA (.enable false) == ({},.rejected)
#guard transition active .favorB (.enable false) == ({},.rejected)
#guard transition active .favorA .keep == (active,.reused)
#guard transition active .favorB .keep == ({},.rejected)
#guard [⟨0,3,1⟩, ⟨1,0,1⟩, ⟨1,4,1⟩, ⟨1,255,1⟩, ⟨1,1,3⟩, ⟨1,1,1⟩].all fun o =>
  update active .favorA o true false == ({},[.rejected])
#guard update active .favorA (encode .favorA) false false == ({},[.exhausted])
#guard (batch {} [] []).isSome && (batch active [] (List.replicate 32 q)).isSome
#guard (batch active (List.replicate 32 q) [q]).isNone &&
  (batch {} [] (List.replicate 33 q)).isNone
#guard (respond active [q] (List.replicate 32 q) ⟨1,1,3⟩ true false).isNone
#guard ((respond active [q] [q] ⟨1,3,1⟩ true false).map (·.events)) == some [.rejected]

private def vetoed := update active .favorB (encode .favorB) true true
#guard vetoed == ({},[.added,.rolledBack])
#guard prices.scheduler 1 vetoed.2 [] == 18
#guard prices.scheduler 1 [.reused] [] == 4

-- Policy veto at activation, then live scratch, wrong comparison, depleted
-- call check, late block veto and two invalid sources in equal rotation.
private def mixed : List Job :=
  let a := [q, {q with live := true}, q, {q with veto := true}, {q with fuel := 1}]
  let b := [q, {q with offer := some (RV64.emit ⟨8,rfl⟩ .single,1)},
    {q with checkCredit := false}, q, {q with source := original.dropLast}]
  (batch vetoed.1 a b).getD []

#guard mixed.map Prod.fst == [false,true,false,true,false,true,false,true,false,true]
#guard (trace .cold (mixed.map Prod.snd)).map (·.next.count) == [1,2,0,0,1,1,0,1,0,0]
#guard (trace .cold (mixed.map Prod.snd)).map (·.work) ==
  [.skip,.check,.skip,.skip,.skip,.skip,.check,.skip,.skip,.skip]
#guard (trace .cold (mixed.map Prod.snd)).map (·.rollback) ==
  [false,false,false,false,false,false,true,false,false,false]
#guard project false (publish .cold mixed) ==
  [some (0,0,0), some (0,7,0), some (0,0,0), some (0,0,0), none]
#guard project true (publish .cold mixed) ==
  [some (0,0,0), some (0,0,0), some (0,0,0), some (0,0,0), none]
#guard (alerts (project false (publish .cold mixed))).isNone
#guard (step .warm {q with checkCredit := false}).work == .skip

private def burst (offset n : Nat) : List Request :=
  (List.range n).map fun i =>
    let x := match (offset + i) % 8 with
      | 0 => 2147483648
      | 1 => 2147483647
      | 2 => 6
      | 3 => 7
      | _ => offset + i
    fixture (BitVec.ofNat 32 x)

private def phases := [(burst 0 24, burst 48 8), (burst 24 8, burst 56 24),
                       (burst 32 16, burst 80 16)]

/-- Peer dispatches since previous service. The idle tail after drain is excluded. -/
private def waitPeak (t : Bool) (js : List Job) : Nat := Id.run do
  let mut gap := 0
  let mut peak := 0
  for j in js do
    if t == j.1 then
      peak := max peak gap
      gap := 0
    else gap := gap + 1
  return peak

private def replay (fixed : Option Policy) (fault : Bool) : IO (List Nat) := do
  let mut c : Control := { running := fixed.getD .equal }
  let mut events := []
  let mut jobs := []
  let mut peak := 0
  let mut obs := 0
  for (as,bs) in phases do
    let js ← if fixed.isNone then do
      let intent := demand as.length bs.length
      let some frame := respond c as bs (encode intent) true (fault && intent == .favorB)
        | throw (IO.userError "adaptive admission")
      obs := obs + 1
      events := events ++ frame.events
      c := frame.control
      pure frame.jobs
    else do
      let some js := batch c as bs | throw (IO.userError "fixed admission")
      pure js
    for t in [false,true] do
      let expected := if t then bs else as
      unless (project t js).map (·.input) == expected.map (·.input) do
        throw (IO.userError "FIFO")
      peak := max peak (waitPeak t js)
    jobs := jobs ++ js
  let qs := jobs.map Prod.snd
  let rs := trace .cold qs
  let out := publish .cold jobs
  unless jobs.length == 96 && rs.length == 96 && out.length == 96 && peak ≤ 3 do
    throw (IO.userError "completion or service bound")
  unless words rs == 97 && (rs.filter (·.work == .check)).length == 1 &&
      (rs.filter (·.work == .reuse)).length == 94 do
    throw (IO.userError "block accounting")
  let mut counts := []
  for t in [false,true] do
    let xs := phases.flatMap (fun ab => if t then ab.2 else ab.1)
    let oracle := xs.map fun x => decide (x.input.toInt < 7)
    let expected : List Result := oracle.map fun b => some (if b then 1 else 0,0,0)
    let ys := project t out
    let count := (oracle.filter id).length
    unless ys == expected && alerts ys == some count do throw (IO.userError "count")
    counts := counts ++ [count]
  -- Static compact is eligible only on this clean call stream.
  let some (code,k) := RV64.recompile original false 2 | throw (IO.userError "lift")
  unless code == target && k == 1 do throw (IO.userError "compact block")
  for x in qs, r in rs do
    let a := RV64.word x.input.toInt
    let expected : Int := if x.input.toInt < 7 then 1 else 0
    let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x.input.toInt] mask.bits
      | throw (IO.userError "VM")
    unless eligible x && !x.veto &&
        y == expected &&
        reference x == some (RV64.word expected,7,0) &&
        RV64.exec code k a x.scratch == some (RV64.word expected,100,0) &&
        r.result == some (RV64.word expected,if r.next.ready then 100 else 7,0) do
      throw (IO.userError "static or selected execution")
  let sched := prices.scheduler obs events jobs
  let pair := sched + prices.calls.baseline qs
  let compact := sched + prices.calls.validation + jobs.length * prices.calls.wordCost
  let adaptive := prices.total obs events jobs
  let row := [jobs.length, peak, switches none jobs, sched, pair, compact, adaptive] ++ counts
  IO.println s!"{repr fixed} veto={fault} {row}"
  return row

def run : IO Unit := do
  IO.println "policy veto [calls, maxWait, changes, scheduler, pair, compact, selector, A, B]"
  let rows := [← replay (some .equal) false, ← replay (some .favorA) false,
    ← replay (some .favorB) false, ← replay none false, ← replay none true]
  unless rows == [[96,1,63,540,2460,1508,1902,15,12],
                  [96,3,35,428,2348,1396,1790,15,12],
                  [96,3,34,424,2344,1392,1786,15,12],
                  [96,3,63,576,2496,1544,1938,15,12],
                  [96,3,63,582,2502,1550,1944,15,12]] do
    throw (IO.userError "cost or service regression")

end RecompileRV64ScheduleTests

def main : IO Unit := RecompileRV64ScheduleTests.run
