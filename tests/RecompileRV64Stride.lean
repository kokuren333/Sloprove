import AxiomProofs.RecompileRV64Stride

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride

namespace RecompileRV64StrideTests

private def a : Window := ⟨1,0,[6,6,7,7,7,7,7],fixture 7,rfl⟩
private def b : Window := ⟨1,2,[7,7,7,7,7,7,6],fixture 7,rfl⟩
private def veto := { b with last := { b.last with veto := true } }
private def changed := { b with front := [6,7,7,7,7,7,6] }
private def c : Window := ⟨1,4,[7,7,7,7,6,7,2147483648],fixture 2147483647,rfl⟩
private def d : Window := ⟨1,6,[7,7,6,7,2147483648,2147483647,-1],fixture 6,rfl⟩
private def old := (serve .adaptive none a).next
private def inspect (s : Option Cache) :=
  s.map fun k => (k.stream,k.cursor,k.overlap,k.bits,k.count,k.selector.count)

#guard
  let first := poll .adaptive ⟨none,some a,1⟩
  let wait := poll .adaptive { first.1 with pending := some veto }
  let last := poll .adaptive { wait.1 with credit := 1 }
  let extra := poll .adaptive last.1
  first.2.map Outcome.published == some [2] && first.1.credit == 0 &&
    wait.2.isNone && wait.1.pending.map Window.cursor == some 2 &&
    inspect wait.1.installed == inspect old && last.1.credit == 0 &&
    last.1.pending.isNone && extra.2.isNone && inspect extra.1.installed == inspect last.1.installed &&
    last.1.installed.map (fun k => (k.cursor,k.count,k.selector.count)) == some (2,1,0) &&
    last.2.any fun o => o.recovered && o.slid && o.published == [1] &&
      o.reports.length == 10 && (o.reports.take 2).map Report.work == [.reuse,.reuse] &&
      (o.reports.drop 2).all (fun r => r.block == some (original,2))

private def miss (s : Option Cache) (w : Window) (n : Nat) :=
  let o := serve .adaptive s w
  !o.slid && o.published == [n] && o.reports.length == 8 &&
    o.reports.all fun r => r.block == some (original,2) && r.work == .skip

#guard miss old changed 2 && miss old { b with stream := 2 } 1 &&
  miss old { b with cursor := 3 } 1 && miss old { b with cursor := 1 } 1
#guard (List.range 6).all fun i => miss old { b with
  front := b.front.set i 6,
  width := by simp [b] } 2
#guard miss (serve .adaptive none { a with cursor := 65534 }).next { b with cursor := 0 } 1 &&
  miss (serve .adaptive none { a with cursor := 65535 }).next { b with cursor := 1 } 1 &&
  (serve .adaptive (serve .adaptive none { a with cursor := 65533 }).next
    { b with cursor := 65535 }).slid
#guard
  let wrong := Recompile.RV64.emit ⟨8,rfl⟩ .single
  [{ b.last with live := true }, { b.last with offer := some (wrong,1) },
    { b.last with offer := some (target.dropLast,1) }, { b.last with offer := some (target,2) },
    { b.last with offer := none }].all fun q => miss old { b with last := q } 1
#guard [{ b.last with fuel := 1 }, { b.last with source := original.dropLast },
    { b.last with offer := some (target ++ [0],1) }, { b.last with fuel := 3 }].all fun q =>
  let o := serve .adaptive old { b with last := { q with veto := true } }
  !o.recovered && o.published.isEmpty && o.reports.isEmpty && inspect o.next == inspect old

#guard
  let cold := (serve .adaptive old changed).next
  let no := { c with last := { c.last with checkCredit := false } }
  let noHot := { b with last := { b.last with checkCredit := false } }
  (serve .adaptive old noHot).reports.map Report.work == [.reuse,.reuse] &&
    (serve .adaptive cold no).reports.map Report.work == [.skip,.skip] &&
    (serve .adaptive cold c).reports.map Report.work == [.skip,.check] &&
    (serve .rolling cold c).reports.map Report.work == [.check,.reuse]

#guard [6,7].all fun x =>
  let w : Window := ⟨1,0,List.replicate 7 x,fixture x,rfl⟩
  let k := serve .adaptive none w
  let r := serve .adaptive k.next { w with cursor := 2 }
  k.next.map remaining == some (if x == 6 then 6 else 0) &&
    r.slid && r.published == [if x == 6 then 8 else 0]

private def modes : List Mode := [.pair,.compact,.rolling,.adaptive]
private def scenarios := [[a,b],[a,veto],[a,changed],[a,changed,c],[a,changed,c,d],[a,veto,c]]
private def tariff : Tariff := ⟨⟨4,10,2,8,2,5⟩,3,10,4,6,1⟩

-- One poll per window, one pause before the second, one final empty poll.
private def row (m : Mode) (os : List Outcome) :=
  let rs := os.flatMap Outcome.reports
  let overhead := tariff.overhead m os + os.length + 2
  [rs.length, rs.countP (·.work == .check), rs.countP (·.work == .reuse),
   words os, overhead, tariff.total m os + os.length + 2]

#guard
  let o := serve .adaptive old { changed with last := veto.last }
  o.recovered && !o.slid && o.published == [2] && o.reports.length == 16 &&
    o.reports.all fun r => r.block == some (original,2)

#guard
  let p : Port := ⟨old,some b,255⟩
  let (done,r) := poll .rolling p
  done.credit == 254 && done.pending.isNone && r.map Outcome.published == some [1] &&
    (poll .rolling done).1.credit == 254 && (poll .rolling done).2.isNone

-- Pin the complete tariff, including the retry, across all six traces.
#guard scenarios.map (fun ws => modes.map fun m => (row m (run m none ws)).getLast?.getD 0) ==
  [[390,268,204,212], [582,460,396,404], [390,268,352,360],
   [582,396,412,428], [774,524,466,482], [774,594,456,472]]

def check : IO Unit := do
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  unless Recompile.Mask.fromBits bits == some mask do throw (IO.userError "lift")
  for ws in scenarios do
    let mut oracle := []
    for w in ws do
      let mut n := 0
      for x in w.samples do
        let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x.toInt] bits
          | throw (IO.userError "VM")
        unless y == (if x.toInt ≤ 6 then 1 else 0) do throw (IO.userError "signed")
        n := n + y.toNat
      oracle := oracle ++ [[n]]
    for m in modes do
      let mut p : Port := {}
      let mut os := []
      for w in ws, i in [0:ws.length] do
        p := { p with pending := some w }
        if i == 1 then
          let (paused,r) := poll m p
          unless r.isNone && paused.pending.isSome && inspect paused.installed == inspect p.installed do
            throw (IO.userError "pause")
          p := paused
        let (next,some o) := poll m { p with credit := 1 } | throw (IO.userError "poll")
        unless next.credit == 0 && next.pending.isNone && o.recovered == w.last.veto do
          throw (IO.userError "reservation")
        p := next
        os := os ++ [o]
      unless (poll m p).2.isNone && os.map Outcome.published == oracle &&
          row m os == row m (run m none ws) do throw (IO.userError "replay")
      IO.println s!"{oracle} {repr m} {row m os}"

end RecompileRV64StrideTests

def main : IO Unit := RecompileRV64StrideTests.check
