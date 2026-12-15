import AxiomProofs.RecompileRV64Mixed

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace RecompileRV64MixedTests

private def samples (t : Bool) : List Int :=
  if t then [7,9,6,7,0,10,8,7,-8,6,2,0,6,-128]
  else [-2147483648,-2,0,6,6,-7,1,5,7,8,9,2147483647,7,8]

private def start (t : Bool) (i : Nat) :=
  (if t then [0,3,5,6] else [0,1,3,6])[i]?.getD 0

-- 0 clean, 1 mutate B's second frame, 2 mutate every successor.
-- The changed sample always leaves before the next window.
private def frame (caseId : Nat) (t : Bool) (i : Nat) :=
  let xs := ((samples t).drop (start t i)).take 8
  if (caseId == 1 && t && i == 1) || (caseId == 2 && i != 0) then
    xs.set 0 (if xs.headD 0 < 7 then 7 else 6)
  else xs

private def bank (caseId : Nat) (fault t : Bool) (i : Nat) : Entry :=
  let x := fun j => BitVec.ofInt 32 ((frame caseId t i)[j]?.getD 0)
  let q := { fixture (x 7) with veto := fault && t && i == 3 }
  ⟨⟨if t then 1 else 0,(start t i).toUInt16,[x 0,x 1,x 2,x 3,x 4,x 5,x 6],q,rfl⟩,rfl,rfl⟩

private def polls (n : Nat) := List.replicate n (MixedAction.work .poll)
private def before := List.replicate 4 (MixedAction.work (.arrive false)) ++
  List.replicate 4 (.work (.arrive true)) ++ polls 3
private def actions := before ++ [.suspend false,.work .pause] ++ polls 6
private def modes : List Mode := [.pair,.compact,.rolling,.adaptive]
private def prices : Tariff := ⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩

private def inspect (k : Option Cache) :=
  k.map fun c => (c.stream,c.cursor,c.overlap,c.bits,c.count,c.selector.count)

#guard
  let b := bank 0 true
  let pre := (mixedRun b .rolling {} before).1
  let pause := mixedRun b .rolling pre [.suspend false,.work .pause]
  let done := mixedRun b .rolling pause.1 (polls 6)
  pre.a.cursor == 2 && pre.b.cursor == 1 && pre.a.cache.isSome && pre.b.cache.isSome &&
    pre.active == ⟨true,1,1⟩ && pause.2.isEmpty && pause.1.active == pre.active &&
    pause.1.a.cache.isNone && inspect pause.1.b.cache == inspect pre.b.cache &&
    done.2.map (fun e => (e.job,e.ordinal,e.waited,e.result.slid,e.result.reports.length)) ==
      [(true,1,2,true,3),(false,2,1,false,8),(false,3,2,true,3),
       (true,2,0,true,2),(true,3,0,true,9)] &&
    done.1.b.cache.map (·.selector.count) == some 0 &&
    done.1.a.cache.map (·.selector.count) == some 2

private def old := (mixed .rolling none (bank 0 false true 0)).next
private def b := (bank 0 false true 1).window

private def miss (w : Window) :=
  (acceptWindow w).any fun a =>
    let o := mixed .rolling old a
    !o.slid && o.reports.length == 8 && o.reports.all (·.block == some (original,2)) &&
      o.published == [(w.samples.filter fun x => x.toInt ≤ 6).length]

#guard
  let wrong := Recompile.RV64.emit ⟨8,rfl⟩ .single
  [{ b.last with live := true },{ b.last with offer := some (target.dropLast,1) },
    { b.last with offer := some (wrong,1) },{ b.last with offer := some (target,2) }].all
      (fun q => miss { b with last := q }) && miss { b with stream := 0 } &&
    miss { b with cursor := 4 } && miss { b with cursor := 0 }

#guard
  [{ b.last with fuel := 1 },{ b.last with source := original.dropLast },
   { b.last with offer := some (target ++ [0],1) }].all fun q =>
    (acceptWindow { b with last := q }).isNone

#guard
  let a := bank 0 false true 0
  let seedAt := fun n => mixed .rolling none { a with window := { a.window with cursor := n } }
  let test := fun n k => (seedAt n).next.any fun c => distance .rolling c { b with cursor := k } == 3
  test 65532 65535 && !test 65533 0 && !test 65535 2

-- Same contribution, different raw sample. Reject every overlap position.
#guard [1,2,3].all fun d =>
  let w : Window := ⟨9,0,List.replicate 7 6,fixture 6,rfl⟩
  let initial := mixed .rolling none ⟨w,rfl,rfl⟩
  let u := { w with cursor := d.toUInt16 }
  let hit := mixed .rolling initial.next ⟨u,rfl,rfl⟩
  hit.slid && hit.reports.length == d && hit.published == [8] &&
    (List.range (8-d)).all fun j =>
      let v := { u with front := u.front.set j 5, width := by simp [u,w] }
      let r := mixed .rolling initial.next ⟨v,rfl,rfl⟩
      !r.slid && r.reports.length == 8 && r.published == [8]

#guard
  let no := { b with last := { b.last with checkCredit := false } }
  let hot := mixed .rolling old ⟨no,rfl,rfl⟩
  let cold := mixed .rolling none ⟨no,rfl,rfl⟩
  hot.reports.map Report.work == [.reuse,.reuse,.reuse] && cold.reports.length == 8 &&
    cold.reports.all (fun r => r.work == .skip && r.block == some (original,2))

private def totals (cs : List MixedAction) (k : Nat) (fault : Bool) :=
  modes.map fun m => mixedCost prices m cs (mixedRun (bank k fault) m {} cs).2

-- Eight publications plus a final drained poll. The same mandatory
-- suspension is processed by all four deployments.
#guard [0,1,2].map (fun k => totals actions k false) ==
  [[1599,1105,765,789],[1599,1105,901,933],[1599,1105,1505,1529]]
#guard [0,1,2].map (fun k => totals actions k true) ==
  [[1791,1297,957,981],[1791,1297,1093,1125],[1791,1297,1697,1721]]

private def partialTrace (n : Nat) := before ++ [.suspend false,.work .pause] ++ polls n

#guard [1,2,3].map (fun n => totals (partialTrace n) 1 true) ==
  [[808,564,566,582],[1010,708,720,744],[1203,837,793,817]]

-- With no intervening service, the vetoed draft cannot be the installed
-- selector. A fresh eligible suffix has to validate again after recovery.
#guard
  let r := mixedRun (bank 0 true) .rolling {} actions
  let w : Window := ⟨1,7,[7,-8,6,2,0,6,-128],fixture 7,rfl⟩
  let o := mixed .rolling r.1.b.cache ⟨w,rfl,rfl⟩
  o.slid && o.published == [6] && o.reports.map Report.work == [.check]

#guard
  let u : Window := ⟨1,0,List.replicate 7 7,fixture 7,rfl⟩
  let first := mixed .adaptive none ⟨u,rfl,rfl⟩
  let v := { u with cursor := 3, last := { u.last with veto := true } }
  let last := mixed .adaptive first.next ⟨v,rfl,rfl⟩
  last.recovered && last.slid && last.reports.length == 11 && last.published == [0]

def check : IO Unit := do
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  unless Recompile.Mask.fromBits bits == some mask do throw (IO.userError "lift")
  for k in [0,1,2] do
    for fault in [false,true] do
      for m in modes do
        let (s,es) := mixedRun (bank k fault) m {} actions
        unless s.drained && s.a.cursor == 4 && s.b.cursor == 4 && es.length == 8 do
          throw (IO.userError "incomplete")
        let mut a := 0
        let mut bIndex := 0
        let mut wa := 0
        let mut wb := 0
        for e in es do
          let i := if e.job then bIndex else a
          let ready := if e.job then a < 4 else bIndex < 4
          wa := if e.job && ready then wa + 1 else 0
          wb := if !e.job && ready then wb + 1 else 0
          let o := e.result
          unless e.ordinal == i && i < 4 && e.contested == ready && e.waited == max wa wb &&
              e.waited ≤ 2 && o.recovered == (fault && e.job && i == 3) &&
              o.reports.length ≤ 16 && Schedule.words o.reports ≤ 32 &&
              o.reports.countP (·.work == .check) ≤ 1 do
            throw (IO.userError "FIFO, wait, veto or budget")
          if o.recovered then
            unless (o.reports.map Report.block).drop (o.reports.length - 8) == List.replicate 8 (some (original,2)) do
              throw (IO.userError "retry")
          let xs := frame k e.job i
          let mut n := 0
          for x in xs do
            let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x] bits
              | throw (IO.userError "VM")
            unless y == (if x ≤ 6 then 1 else 0) do throw (IO.userError "signed")
            n := n + y.toNat
          unless xs.length == 8 && n ≤ 8 && o.published == [n] && o.next.any (fun c =>
              c.count == n && c.bits == xs.map (fun x => decide (x < 7)) && c.overlap == xs.tail.map (BitVec.ofInt 32) &&
              c.cursor.toNat == start e.job i) do throw (IO.userError "publication or cache")
          if e.job then bIndex := bIndex + 1 else a := a + 1
        let os := es.map Publication.result
        let rs := os.flatMap Outcome.reports
        let row := [rs.length,rs.countP (·.work == .check),rs.countP (·.work == .reuse),
          words os,mixedCost prices m actions es]
        IO.println s!"{k} {fault} {repr m} {os.flatMap Outcome.published} {row}"
  for n in [0,1,2,3,4,5] do
    IO.println s!"prefix {n} {totals (partialTrace n) 1 true}"

end RecompileRV64MixedTests

def main : IO Unit := RecompileRV64MixedTests.check
