import AxiomProofs.RecompileRV64Cooldown

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace RecompileRV64CooldownTests

inductive Profile where
  | changing | clean | brief | unstable | both
deriving DecidableEq, Repr

private def frame (k : Profile) (t : Bool) (i : Nat) : List Int :=
  let values : List Int := [-2147483648,6,7,-1,2147483647,8,0,7,5]
  let xs := (List.range 8).map fun j => values[(i+j+3*t.toNat)%9]?.getD 0
  let changed := match k with
    | .changing => t && 4 ≤ i && i < 12
    | .clean => false
    | .brief => t && 4 ≤ i && i < 6
    | .unstable => t && i != 0
    | .both => i != 0
  if changed then xs.set 0 (if xs.headD 0 < 7 then 7 else 6) else xs

private def bank (k : Profile) (fault t : Bool) (i : Nat) : Entry :=
  let x := fun j => BitVec.ofInt 32 ((frame k t i)[j]?.getD 0)
  let q := { fixture (x 7) with veto := fault && t && i == 15 }
  ⟨⟨0,i.toUInt16,[x 0,x 1,x 2,x 3,x 4,x 5,x 6],q,rfl⟩,rfl,rfl⟩

private def polls (n : Nat) := List.replicate n (MixedAction.work .poll)
private def actions (n : Nat) :=
  List.replicate 16 (MixedAction.work (.arrive false)) ++
  List.replicate 16 (.work (.arrive true)) ++ polls (min n 12) ++
  (if 12 ≤ n then [MixedAction.work .pause] else []) ++ polls (n-12)

private def strategies : List Strategy :=
  [.fixed false false,.fixed true true,.fixed true false,.fixed false true,.feedback]

private def prices : Tariff := ⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩

private def totals (k : Profile) (fault : Bool) (n : Nat) :=
  strategies.map fun p =>
    let cs := actions n
    selectCost prices 2 p cs (selectRun (bank k fault) p {} cs)

-- Both jobs use stream zero. B enters cooldown on its sixth publication.
#guard
  let b := bank .changing false
  let pre := (selectRun b .feedback {} (actions 12)).last
  let afterA := (selectRun b .feedback pre (polls 2)).last
  let one := (selectRun b .feedback afterA (polls 1)).last
  let reset := (selectTick b .feedback one (.suspend true)).next
  let two := (selectRun b .feedback one (polls 1)).last
  pre.a == .clear && pre.b == .skipTwo && afterA.b == .skipTwo &&
    one.b == .skipOne && reset.b == .clear && reset.queues.b.cache.isNone &&
    reset.queues.a.cache.isSome && two.b == .clear && two.queues.b.cursor == 8

private def second (q : Request) :=
  let w := (bank .clean false false 1).window
  { w with last := q }

private def q := (bank .clean false false 1).window.last

-- A hot slot cannot authorize a different key. No source fallback
-- exists when admission fails, even if the proposed single is valid.
#guard [{ q with fuel := 1 },{ q with source := original.dropLast },
    { q with offer := some (target ++ [0],1) }].all fun x =>
  (acceptWindow (second x)).isNone

#guard
  let wrong := Recompile.RV64.emit ⟨8,rfl⟩ .single
  [{ q with live := true },{ q with offer := some (target.dropLast,1) },
   { q with offer := some (wrong,1) },{ q with offer := some (target,2) }].all fun x =>
    (acceptWindow (second x)).any fun a =>
      let b := fun t i => if i == 1 then a else bank .clean false t i
      let warm := (selectRun b .feedback {} [.work (.arrive false),.work (.arrive false),
        .work .poll]).last
      [Cooldown.clear,.skipOne].all fun phase =>
        (selectTick b .feedback { warm with a := phase } (.work .poll)).publication.any fun e =>
          !e.result.slid && e.result.reports.map Report.block == List.replicate 8 (some (original,2)) &&
          e.result.published == [((frame .clean false 1).filter (· ≤ 6)).length]

-- Veto during a miss cancels its evidence. During bypass it consumes
-- just one turn. Deny validation on the next compact recount.
private def faultAt (j : Nat) (t : Bool) (i : Nat) : Entry :=
  let a := bank .changing false t i
  let q' := { a.window.last with veto := t && i == j, checkCredit := i != 7 }
  ⟨{ a.window with last := q' },rfl,rfl⟩

#guard
  let m := selectRun (faultAt 5) .feedback {} (actions 12)
  let c := selectRun (faultAt 6) .feedback {} (actions 15)
  let next := selectTick (faultAt 6) .feedback c.last (.work .poll)
  m.last.b == .clear && c.last.b == .skipOne &&
    [m,c].all (fun r => r.events.getLast?.any fun e =>
      e.result.recovered && e.result.published.length == 1 && e.result.reports.length == 16 &&
      e.result.next.any (·.selector.count == 0)) &&
    next.publication.any (fun e => !next.probed && e.result.reports.length == 8 &&
      e.result.reports.all (fun x => x.work == .skip && x.block == some (original,2)))

private def expected : Profile → List Nat
  | .changing => [4321,2915,2951,4285,2757]
  | .clean => [4321,1581,2951,2951,1713]
  | .brief => [4321,1919,2951,3289,2235]
  | .unstable => [4321,4071,2951,5441,3709]
  | .both => [4321,6561,5441,5441,5705]

def check : IO Unit := do
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  unless Recompile.Mask.fromBits bits == some mask do throw (IO.userError "lift")
  let mut suite := List.replicate 5 0
  let mut hindsight := 0
  for k in [Profile.changing,.clean,.brief,.unstable,.both] do
    for fault in [false,true] do
      let costs := totals k fault 32
      unless costs == (expected k).map (· + if fault then 192 else 0) do
        throw (IO.userError "cost regression")
      suite := List.zipWith (· + ·) suite costs
      let [cc,rr,rc,cr,_] := costs | throw (IO.userError "policies")
      hindsight := hindsight + min (min cc rr) (min rc cr)
      IO.println s!"{repr k} veto={fault} {costs}"
      for p in strategies do
        let b := bank k fault
        let cs := actions 32
        let r := selectRun b p {} cs
        let s := r.last.queues
        unless s.drained && s.a.cursor == 16 && s.b.cursor == 16 && r.events.length == 32 do
          throw (IO.userError "incomplete")
        let mut a := 0
        let mut j := 0
        let mut wa := 0
        let mut wb := 0
        for e in r.events do
          let i := if e.job then j else a
          let ready := if e.job then a < 16 else j < 16
          wa := if e.job && ready then wa + 1 else 0
          wb := if !e.job && ready then wb + 1 else 0
          let o := e.result
          unless e.ordinal == i && i < 16 && e.contested == ready && e.waited == max wa wb &&
              e.waited ≤ 2 && o.recovered == (fault && e.job && i == 15 && a == 16) &&
              o.reports.length ≤ 16 && Schedule.words o.reports ≤ 32 &&
              o.reports.countP (·.work == .check) ≤ 1 do
            throw (IO.userError "FIFO, wait, veto or budget")
          if o.recovered then
            unless (o.reports.map Report.block).drop (o.reports.length-8) ==
                List.replicate 8 (some (original,2)) && o.next.any (·.selector.count == 0) do
              throw (IO.userError "retry")
          let xs := frame k e.job i
          let mut n := 0
          for x in xs do
            let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x] bits
              | throw (IO.userError "VM")
            unless y == (if x ≤ 6 then 1 else 0) do throw (IO.userError "signed")
            n := n + y.toNat
          unless xs.length == 8 && o.published == [n] && o.next.any (fun cache =>
              cache.count == n && cache.bits == xs.map (fun x => decide (x < 7)) &&
              cache.overlap == xs.tail.map (BitVec.ofInt 32) && cache.cursor.toNat == i) do
            throw (IO.userError "publication or cache")
          if e.job then j := j + 1 else a := a + 1
        let os := r.events.map Publication.result
        let rs := os.flatMap Outcome.reports
        let row := [r.probes,os.countP (·.slid),rs.length,rs.countP (·.work == .check),
          rs.countP (·.work == .reuse),words os,dispatches r.events,changes r.events]
        if k == .changing then IO.println s!"{repr p} {row}"
        if p == .feedback && k == .changing then
          unless r.probes == 28 && feedbackOps cs r == 66 &&
              selectCost prices 4 p cs r < costs[1]?.getD 0 &&
              selectCost prices 5 p cs r > costs[1]?.getD 0 do throw (IO.userError "margin")
        for roll in [false,true] do
          if p == .fixed roll roll then
            let m := if roll then Mode.rolling else Mode.compact
            let fixed := (mixedRun b m {} cs).2
            unless mixedCost prices m cs fixed == selectCost prices 2 p cs r do
              throw (IO.userError "fixed tariff")
  unless suite == [44170,35054,35450,43774,33198] && hindsight == 28334 do
    throw (IO.userError "suite totals")
  IO.println s!"suite {suite} fixed per trace {hindsight}"
  let mut wins := #[]
  for n in List.range 33 do
    let [cc,rr,rc,cr,feedback] := totals .changing false n | throw (IO.userError "policies")
    if feedback < min (min cc rr) (min rc cr) then wins := wins.push n
  unless wins == #[15,16,17,18,28,29,30,31,32] do throw (IO.userError "crossover")
  IO.println s!"winning prefixes {wins}"

end RecompileRV64CooldownTests

def main : IO Unit := RecompileRV64CooldownTests.check
