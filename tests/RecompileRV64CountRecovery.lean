import AxiomProofs.RecompileRV64CountRecovery

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open Recompile.RV64.Adaptive.Schedule.Resume.Fair (Entry acceptWindow)

namespace RecompileRV64CountRecoveryTests

-- Last two samples are for the valid suffix after refusal.
private def source : List Int := [6,6,7,7,7,7,7,7,6,7,-1,7,6,6]

private def entry (start : Nat) : Entry :=
  let x := fun j => BitVec.ofInt 32 (source[start+j]?.getD 0)
  ⟨⟨1,start.toUInt16,[x 0,x 1,x 2,x 3,x 4,x 5,x 6],fixture (x 7),rfl⟩,rfl,rfl⟩

private def third (k : Nat) : Trial :=
  ⟨entry 4,if k = 0 then none else some 3,if k = 2 then some 0 else none⟩

private def prior (reset : Bool) : List Command :=
  [.submit ⟨entry 0,none,none⟩,.submit ⟨entry 2,none,none⟩] ++
    if reset then [.suspend] else []

private def batch (reset : Bool) (k : Nat) := prior reset ++ [.submit (third k)]

private def later : Command := .submit ⟨entry 6,none,none⟩

private def sample (m : Mode) (reset : Bool) (k : Nat) :=
  Stride.CountRecovery.replay m (batch reset k) (by cases reset <;> simp [batch,prior])

private def rates : Rates := ⟨⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩,5,16,2,3⟩
private def modes : List Mode := [.pair,.compact,.rolling,.adaptive]

private def key (s : Option Cache) :=
  s.map fun c => (c.stream,c.cursor,c.overlap,c.bits,c.count,c.selector.count)

private def audit (r : Run) :=
  (r.stopped,key r.slot,r.published,r.rows.map fun row => row.map fun a =>
    (key a.install,a.first,a.second,a.shifted,
      a.reports.map fun z => (z.next.count,z.work,z.rollback,z.result)))

private def w := (entry 4).window

-- No fallback for an unauthorized or unbounded entry.
#guard [{ w.last with fuel := 1 },{ w.last with source := original.dropLast },
  { w.last with offer := some (target ++ [0],1) }].all fun q =>
    (acceptWindow { w with last := q }).isNone

-- A populated cache cannot authorize the compact block after a key change.
#guard
  let old := (run .rolling none (prior false)).slot
  let wrong := Recompile.RV64.emit ⟨8,rfl⟩ .single
  [{ w.last with live := true },{ w.last with offer := some (wrong,1) },
    { w.last with offer := some (target.dropLast,1) }].all fun q =>
      (acceptWindow { w with last := q }).any fun e =>
        let a := attempt .rolling old ⟨e,none,some 255⟩
        mark (some a) == .publish 2 false && a.shifted == 0 &&
          a.reports.map Report.block == List.replicate 8 (some (original,2))

#guard
  let e : Entry := ⟨{ w with last := { w.last with veto := true } },rfl,rfl⟩
  let a := attempt .rolling none ⟨e,none,some 255⟩
  let b := attempt .rolling none ⟨e,none,none⟩
  a.first == some 2 && a.second == some 255 && mark (some a) == .refuse &&
    mark (some b) == .publish 2 true && b.install.map (·.selector.count) == some 0

#guard
  let u : Window := ⟨0,0,List.replicate 7 (-2147483648),fixture (-1),rfl⟩
  let v : Window := ⟨0,1,List.replicate 7 7,fixture 2147483647,rfl⟩
  let a := attempt .pair none ⟨⟨u,rfl,rfl⟩,some 0,some 8⟩
  let b := attempt .pair a.install ⟨⟨v,rfl,rfl⟩,some 8,some 1⟩
  mark (some a) == .publish 8 true && a.reports.length == 16 &&
    Schedule.words a.reports == 32 && mark (some b) == .refuse

-- Same retry reservation and charges in every mode, including refusal.
#guard
  let totals := fun reset => [0,1,2].map fun k =>
    modes.map fun m => total rates m (sample m reset k)
  totals false == [[646,460,322,330],[840,654,516,524],[839,653,515,523]] &&
    totals true == [[655,475,421,437],[849,669,615,631],[848,668,614,630]]

def check : IO Unit := do
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  unless Recompile.Mask.fromBits bits == some mask do throw (IO.userError "lift")
  let mut counts := []
  for i in [0,2,4,6] do
    let mut n := 0
    for x in (source.drop i).take 8 do
      let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x] bits
        | throw (IO.userError "encoded VM")
      unless y == (if x ≤ 6 then 1 else 0) do throw (IO.userError "signed")
      n := n + y.toNat
    counts := counts ++ [n]
  unless counts == [2,1,2,4] do throw (IO.userError "fixture")
  for reset in [false,true] do
    for k in [0,1,2] do
      for m in modes do
        let r := sample m reset k
        let old := (run m none (prior reset)).slot
        let rows := r.rows.filterMap id
        let some a := rows.getLast? | throw (IO.userError "missing attempt")
        let rs := rows.flatMap Attempt.reports
        let retries := rows.countP (·.second.isSome)
        let shifted := if m.slides && !reset then 2 else 0
        unless rows.length == 3 && r.stopped == (k == 2) &&
            r.published == counts.take (if k == 2 then 2 else 3) &&
            a.first == some (if k == 0 then 2 else 3) && a.shifted == shifted &&
            a.second == (if k == 0 then none else if k == 1 then some 2 else some 0) &&
            retries == (if k == 0 then 0 else 1) &&
            (k == 0 || (a.reports.map Report.block).drop (a.reports.length - 8) == List.replicate 8 (some (original,2))) &&
            (k != 1 || r.slot.map (·.selector.count) == some 0) do
          throw (IO.userError "private results, retry or publication")
        let longer := run m none (batch reset k ++ [later])
        if k == 2 then
          unless key r.slot == key old && old.isNone == reset &&
              audit r == audit longer && total rates m r == total rates m longer &&
              audit r == audit (run m none (batch reset k ++ [.suspend,later])) do
            throw (IO.userError "terminal refusal")
        else
          unless longer.published == counts do throw (IO.userError "valid suffix")
        IO.println s!"{reset} {k} {repr m} {r.published} {retries} {rs.length} {Schedule.words rs} {total rates m r}"

end RecompileRV64CountRecoveryTests

def main : IO Unit := RecompileRV64CountRecoveryTests.check
