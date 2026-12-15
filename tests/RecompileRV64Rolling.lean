import AxiomProofs.RecompileRV64Rolling

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling

namespace RecompileRV64RollingTests

private def a : Window := ⟨1, 0, [2147483648,7,6,2147483647,0,-1,8], fixture 7, rfl⟩
private def b : Window := ⟨1, 1, [7,6,2147483647,0,-1,8,7], fixture 9, rfl⟩
private def c : Window := ⟨1, 2, [6,2147483647,0,-1,8,7,9], fixture 6, rfl⟩
private def veto := { b with last := { b.last with veto := true } }
private def modes : List Mode := [.pair, .compact, .rolling, .adaptive]
private def old := (execute .adaptive none a).next
private def prices : Tariff := ⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩

private def inspect (s : Option Cache) :=
  s.map fun k => (k.cursor, k.count, k.bits, k.selector.count)

#guard
  let trial := stage .adaptive old veto
  let stop := commit old trial true
  let done := execute .adaptive old veto
  trial.slid && trial.reports.length == 1 && trial.candidate.map Cache.count == some 3 &&
    stop.published.isEmpty && inspect stop.next == inspect old &&
    stop.next.map Cache.cursor == some 0 && stop.next.map Cache.count == some 4 &&
    done.published == [3] && done.recovered && done.reports.length == 9 &&
    done.next.map Cache.cursor == some 1 && done.next.map (·.selector.count) == some 0 &&
    (done.reports.drop 1).all (fun r => r.block == some (original,2))

private def miss (s : Option Cache) (w : Window) (n : Nat) :=
  let o := execute .adaptive s w
  !o.slid && o.published == [n] && o.reports.length == 8 &&
    o.reports.all fun r => r.block == some (original,2) && r.work == .skip

-- Same key and position but a changed first sample. Blind reuse gives three.
#guard miss old { b with front := [0,6,2147483647,0,-1,8,7] } 4
#guard miss old { b with stream := 2 } 3 && miss old { b with cursor := 2 } 3
#guard miss (execute .adaptive none { a with cursor := 65535 }).next { b with cursor := 0 } 3
#guard miss old { b with last := { b.last with live := true } } 3
#guard miss old { b with last := { b.last with offer := some (target.dropLast,1) } } 3
#guard miss old { b with last := { b.last with offer := some (target,2) } } 3
private def wrong := Recompile.RV64.emit ⟨8,rfl⟩ .single
#guard miss old { b with last := { b.last with offer := some (wrong,1) } } 3
#guard [{ b.last with fuel := 1 }, { b.last with source := original.dropLast },
    { b.last with fuel := 3, veto := true }].all fun q =>
  let r := execute .adaptive old { b with last := q }
  r.published.isEmpty && r.reports.isEmpty && !r.recovered && inspect r.next == inspect old

#guard
  let r := execute .adaptive none { a with last := { a.last with checkCredit := false } }
  r.published == [4] && r.reports.all (fun t => t.work == .skip) &&
    r.next.map (·.selector.count) == some 1
#guard
  let r := execute .adaptive old { b with last := { b.last with checkCredit := false } }
  r.slid && r.reports.map Report.work == [.reuse] && r.published == [3]
#guard
  let high : Window := ⟨0, 0, List.replicate 7 6, fixture 6, rfl⟩
  let low : Window := ⟨0, 0, List.replicate 7 7, fixture 7, rfl⟩
  [high,low].all fun w =>
    let rs := replay .adaptive none [w, {w with cursor := 1}]
    rs.map Outcome.slid == [false,true] &&
      rs.map Outcome.published == List.replicate 2 [if w.last.input == 6 then 8 else 0]

private def scenarios := [[a,b,c], [a,veto,c], [a,{b with cursor := 3},c]]

private def row (m : Mode) (ws : List Window) :=
  let os := replay m none ws
  let rs := os.flatMap Outcome.reports
  [rs.length, (rs.filter (·.work == .check)).length, (rs.filter (·.work == .reuse)).length,
    words os, prices.overhead m os, prices.total m os]

#guard scenarios.map (fun ws => modes.map (row · ws)) ==
  [[[24,0,0,48,97,577], [24,1,23,24,151,391], [10,1,9,10,117,217], [10,1,8,11,115,225]],
   [[32,0,0,64,129,769], [32,2,22,40,189,589], [18,2,8,26,155,415], [18,1,7,28,145,425]],
   [[24,0,0,48,97,577], [24,1,23,24,151,391], [24,1,7,40,149,549], [24,1,6,41,147,557]]]

#guard
  let cost := fun m ws => prices.total m (replay m none ws)
  [Mode.compact, .rolling, .adaptive].map (fun m => (cost m [a], cost m [a,b])) ==
    [(137,264), (147,182), (155,190)]

#guard
  let first := execute .adaptive none { a with last := { a.last with veto := true } }
  first.published == [4] && first.recovered && first.reports.length == 16 &&
    (first.reports.filter (·.work == .check)).length == 1 &&
    (first.reports.drop 8).all (fun r => r.block == some (original,2))

def run : IO Unit := do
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
        unless y == (if x.toInt < 7 then 1 else 0) do throw (IO.userError "signed")
        n := n + y.toNat
      oracle := oracle ++ [[n]]
    unless oracle == [[4],[3],[4]] do throw (IO.userError "oracle")
    for m in modes do
      let os := replay m none ws
      unless os.map Outcome.published == oracle do throw (IO.userError "publish")
      IO.println s!"{repr m} {row m ws}"

end RecompileRV64RollingTests

def main : IO Unit := RecompileRV64RollingTests.run
