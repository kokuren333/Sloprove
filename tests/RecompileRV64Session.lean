import AxiomProofs.RecompileRV64Session

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace RecompileRV64SessionTests

-- Same stride-one windows as the cooldown replay. Both streams use key zero.
private def frame (stop : Nat) (t : Bool) (i : Nat) : List Int :=
  let values : List Int := [-2147483648,6,7,-1,2147483647,8,0,7,5]
  let xs := (List.range 8).map fun j => values[(i+j+3*t.toNat)%9]?.getD 0
  if t && 4 ≤ i && i < stop then xs.set 0 (if xs.headD 0 < 7 then 7 else 6) else xs

private def bank (stop : Nat) (fault t : Bool) (i : Nat) : Entry :=
  let x := fun j => BitVec.ofInt 32 ((frame stop t i)[j]?.getD 0)
  let q := { fixture (x 7) with veto := fault && t && i == 15 }
  ⟨⟨0,i.toUInt16,[x 0,x 1,x 2,x 3,x 4,x 5,x 6],q,rfl⟩,rfl,rfl⟩

private def polls (n : Nat) := List.replicate n (Command.work .poll)
private def pre := List.replicate 16 (Command.work (.arrive false)) ++
  List.replicate 16 (.work (.arrive true)) ++ polls 12 ++ [.work .pause,.manage (.add fairId true)]

private def commands := pre ++ [.manage (.enable true false),.manage (.add fairId true)] ++
  polls 3 ++ [.manage .disable] ++ polls 3 ++ [.manage (.enable true false)] ++
  polls 5 ++ [.manage .revert] ++ polls 3 ++
  [.manage (.add fairId true),.manage (.enable false false)] ++ polls 2 ++
  [.manage (.add fairId true),.manage (.enable true true)] ++ polls 4

private def strategies : List Strategy :=
  [.fixed false false,.fixed true true,.fixed true false,.fixed false true,.feedback]

private def cacheOK (stop : Nat) (t : Bool) (l : Line) (present : Bool) :=
  match l.cache with
  | none => !present
  | some c =>
    let i := l.cursor - 1
    let xs := frame stop t i
    present && l.cursor != 0 && c.stream == 0 && c.cursor.toNat == i &&
      c.bits == xs.map (fun x => decide (x ≤ 6)) &&
      c.overlap == xs.tail.map (BitVec.ofInt 32) && c.count == (xs.filter (· ≤ 6)).length

-- Staging and pause preserve B's streak. Refusals while active switch to
-- builtin and clear both jobs. Wrong versions and wrong pins cannot install.
#guard
  let b := bank 12 false
  let staged := (sessionRun b fairId .feedback {} pre).last
  let on := (sessionTick b fairId .feedback staged (.manage (.enable true false))).next
  let warm := (sessionRun b fairId .feedback on (polls 3)).last
  let same := sessionTick b fairId .feedback warm (.manage (.add fairId true))
  let bad : PolicyId := ⟨1,3⟩
  let denied := sessionTick b bad .feedback {} (.manage (.add bad true))
  let reverted := sessionTick b fairId .feedback warm (.manage .revert)
  let stale := sessionTick b fairId .feedback reverted.next (.manage (.enable true false))
  stale.event == some .rejected && stale.next.phase == .builtin && !stale.cleared &&
    staged.phase == .staged && staged.state.b == .skipTwo && staged.state.a == .clear &&
    cacheOK 12 false staged.state.queues.a true && cacheOK 12 true staged.state.queues.b true &&
    on.phase == .enabled && on.state.b == .clear &&
    on.state.queues.a.cache.isNone && on.state.queues.b.cache.isNone &&
    denied.event == some .rejected && denied.next.phase == .builtin &&
    warm.state.queues.active == ⟨true,1,1⟩ && same.next.phase == .enabled && !same.cleared &&
    cacheOK 12 false same.next.state.queues.a true && cacheOK 12 true same.next.state.queues.b true &&
    [Change.add ⟨2,2⟩ true,.add bad true,.add fairId false,
      .enable false false,.enable true true,.revert].all fun op =>
      let r := sessionTick b fairId .feedback warm (.manage op)
      r.next.phase == .builtin && r.cleared && r.publication.isNone &&
        r.next.state.queues.active == warm.state.queues.active &&
        r.next.state.queues.a.cache.isNone && r.next.state.queues.b.cache.isNone

private def first := (bank 0 false false 0).window
private def q := first.last

#guard [{ q with fuel := 1 },{ q with source := original.dropLast },
    { q with offer := some (target ++ [0],1) }].all fun x =>
  (acceptWindow { first with last := x }).isNone

-- The first poll after reset has no old certificate, even on exact overlap.
#guard
  let wrong := Recompile.RV64.emit ⟨8,rfl⟩ .single
  let b := bank 0 false
  let w := (b false 6).window
  let x := w.last
  [{ x with live := true },{ x with offer := some (target.dropLast,1) },
    { x with offer := some (wrong,1) },{ x with offer := some (target,2) },
    { x with checkCredit := false },{ x with checkCredit := false, veto := true }].all fun req =>
      (acceptWindow { w with last := req }).any fun entry =>
        let table := fun t i => if !t && i == 6 then entry else b t i
        let s := (sessionRun table fairId .feedback {} (pre ++ [.manage (.enable true false)])).last
        (sessionTick table fairId .feedback s (.work .poll)).publication.any fun e =>
          !e.result.slid && e.result.published == [((frame 0 false 6).filter (· ≤ 6)).length] &&
          e.result.recovered == req.veto && e.result.reports.length == (if req.veto then 16 else 8) &&
          e.result.reports.all (fun r => r.work == .skip && r.block == some (original,2))

private def expected : Bool → Nat → List Nat
  | true, 12 => [4481,3221,3519,4183,3369]
  | true, 6 => [4481,2889,3519,3851,3037]
  | true, _ => [4481,2557,3519,3519,2705]
  | false, 12 => [4328,2922,2958,4292,2764]
  | false, 6 => [4328,1926,2958,3296,2242]
  | false, _ => [4328,1588,2958,2958,1720]

private def replayOne (stop : Nat) (fault switching : Bool) (p : Strategy) : IO (Nat × Nat) := do
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  unless Recompile.Mask.fromBits bits == some mask do throw (IO.userError "lift")
  let b := bank stop fault
  let cs := if switching then commands else pre ++ polls 20
  let log := sessionRun b fairId p {} cs
  let controls : List Schedule.Event := if switching then
    [.added,.enabled,.added,.disabled,.enabled,.reverted,.added,.exhausted,.added,.rolledBack]
    else [.added]
  unless log.controls == controls && log.events.length == 32 && log.last.state.queues.drained &&
      log.resets == (if switching then 4 else 0) && log.builtinGrants == (if switching then 11 else 16) &&
      sessionOps cs log == (if switching then 74 else 66) &&
      dispatches log.events == 16 && changes log.events == 15 do throw (IO.userError "accounting")
  if switching && p == .feedback then
    let rr := Strategy.fixed true true
    let fixed := sessionRun b fairId rr {} cs
    unless log.probes == 32 && sessionCost 0 p cs log == sessionCost 2 rr cs fixed do
      throw (IO.userError "unpriced margin")
  let mut s : Session := {}
  let mut i := 0
  let mut j := 0
  let mut a := false
  let mut z := false
  let mut misses := 0
  let mut skip := 0
  let mut wait := 0
  for c in cs do
    let r := sessionTick b fairId p s c
    let u := r.next.state
    let n := i+j
    match c with
    | .manage op =>
      let clear := match op with
        | .enable true false | .disable | .revert => true
        | _ => false
      unless r.cleared == clear && u.queues.active == s.state.queues.active &&
          r.publication.isNone && !r.probed do throw (IO.userError "control")
      if clear then
        a := false
        z := false
        misses := 0
        skip := 0
    | .work .poll =>
      let some e := r.publication | throw (IO.userError "no publication")
      let t := n % 4 ≥ 2
      let k := if t then j else i
      let ready := if t then i < 16 else j < 16
      wait := if ready then n%2 + 1 else 0
      let fair := switching && ((12 ≤ n && n < 15) || (18 ≤ n && n < 23))
      let tag := if n%2 == 1 then 0 else if fair then 2 else 4
      let veto := fault && n == 31
      let probe := match p with
        | .feedback => !t || skip == 0
        | .fixed x y => if t then y else x
      let miss := t && 4 ≤ k && k < stop
      let old := if t then z else a
      let o := e.result
      unless e.job == t && e.ordinal == k && e.tag == tag && e.contested == ready &&
          e.waited == wait && r.probed == probe && o.slid == (probe && old && !miss) &&
          o.recovered == veto && o.reports.length ≤ 16 && Schedule.words o.reports ≤ 32 &&
          o.reports.countP (·.work == .check) ≤ 1 do throw (IO.userError "service")
      if veto then
        unless (o.reports.map Report.block).drop (o.reports.length-8) ==
            List.replicate 8 (some (original,2)) && o.next.any (·.selector.count == 0) do
          throw (IO.userError "recovery")
      let mut count := 0
      for x in frame stop t k do
        let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x] bits
          | throw (IO.userError "VM")
        unless y == (if x ≤ 6 then 1 else 0) do throw (IO.userError "signed")
        count := count + y.toNat
      unless o.published == [count] && log.events[n]?.any (fun x =>
          x.job == t && x.ordinal == k && x.result.published == [count]) do
        throw (IO.userError "recount")
      if t then
        j := j+1
        z := true
        if p == .feedback then
          if skip > 0 then skip := skip-1
          else
            misses := if old && miss && !veto then misses+1 else 0
            if misses == 2 then
              misses := 0
              skip := 2
      else
        i := i+1
        a := true
    | _ =>
      unless r.publication.isNone && !r.probed && !r.cleared do throw (IO.userError "idle")
    let cooldown := if skip == 2 then Cooldown.skipTwo else if skip == 1 then .skipOne
                    else if misses == 1 then .missed else .clear
    unless u.queues.a.cursor == i && u.queues.b.cursor == j && u.queues.active.waited == wait%2 &&
        cacheOK stop false u.queues.a a && cacheOK stop true u.queues.b z &&
        u.a == .clear && u.b == cooldown do throw (IO.userError "state")
    s := r.next
  unless i == 16 && j == 16 do throw (IO.userError "partial drain")
  return (sessionCost 2 p cs log,words (log.events.map Publication.result))

def check : IO Unit := do
  for switching in [false,true] do
    for stop in [12,6,0] do
      for fault in [false,true] do
        let rows ← strategies.mapM (replayOne stop fault switching)
        IO.println s!"switch={switching} stop={stop} veto={fault} (units, words) {rows}"
        unless rows.map Prod.fst == (expected switching stop).map (· + if fault then 192 else 0) do
          throw (IO.userError "tariff regression")

end RecompileRV64SessionTests

def main : IO Unit := RecompileRV64SessionTests.check
