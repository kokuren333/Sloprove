import AxiomProofs.RecompileRV64PredicateInterleave

open Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Predicate.CountReplay.Learning
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave
open Recompile.RV64.Adaptive (fixture original target)
open Recompile.RV64.Adaptive.Rolling (Mode Cache)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery (calls)

namespace RecompileRV64PredicateInterleaveTests

private def data : List Int := [-8,6,7,8,-1,0,9,10,6,7,-2147483648,2147483647,6,-1]
private def frame (i : Nat) : Frame :=
  let x := fun j => BitVec.ofInt 32 (data[i+j]?.getD 0)
  ⟨⟨1,i.toUInt16,[x 0,x 1,x 2,x 3,x 4,x 5,x 6],fixture (x 7),rfl⟩,none,none⟩

private def job (starts : List Nat) : Batch :=
  ⟨1,(32 * starts.length).toUInt16,starts.map frame⟩

private def clean := job [0,2,4,6]
private def change (f : Frame) : Batch := { clean with frames := [frame 0,frame 2,f,frame 6] }
private def fault := change { frame 4 with first := some 5, second := some 0 }
private def request (a b : Batch) : Request := ⟨"1:i32:x<7".toUTF8.data.toList,a,b⟩
private def train := request (job [0,1,3]) (job ((List.range 16).map (2 * ·)))
private def rates : Tariff :=
  ⟨⟨⟨⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩,5,16,2,3⟩,12,3⟩,1,2,4,2⟩

private def key (s : Option Cache) :=
  s.map fun c => (c.stream,c.cursor,c.overlap,c.bits,c.count,c.selector.count)

private def oracle (b : Batch) :=
  b.frames.map fun f => (f.window.samples.filter fun x => x.toInt ≤ 6).length

private def body (r : Log) :=
  let words := fun j => Recompile.RV64.Adaptive.Schedule.words (calls (r.job j))
  words false + words true

private def compare (name : String) (old : Scores) (q : Request) (r : Log)
    (expectedUnits expectedWords : List Nat) : IO Unit := do
  let some p := preparePair q | throw (IO.userError "preflight")
  let mut costs := [units rates 4 q (learned old) r + overhead rates r]
  let mut words := [body r]
  for a in [Mode.rolling,.compact] do
    for b in [Mode.rolling,.compact] do
      let m := modes a b
      let f := dispatch m p
      unless f.trace == r.trace && f.failed == r.failed do throw (IO.userError "fixed effects")
      costs := costs ++ [units rates 4 q m f]
      words := words ++ [body f]
  unless costs == expectedUnits && words == expectedWords do
    throw (IO.userError s!"{name} accounting {costs} {words}")
  IO.println s!"{name} units {costs} body {words}"

private def atFault (start : Nat) : Frame := { frame start with first := some 255, second := some 255 }

def check : IO Unit := do
  let (prior,some trained) := replayPair cold train | throw (IO.userError "training")
  unless prior == ⟨1,15⟩ && trained.failed.isNone &&
      (trained.job false).published == oracle train.left &&
      (trained.job true).published == oracle train.right &&
      trained.trace.map Prod.fst == [false,true,false,true,false,true] ++ List.replicate 13 true do
    throw (IO.userError "training drain")
  compare "train" cold train trained [1742,1734,2834,1890,2990] [49,49,139,62,152]
  for j in [false,true] do
    let q := if j then request clean fault else request fault clean
    let (s,some r) := replayPair prior q | throw (IO.userError "terminal")
    let a := r.job j
    let peer := r.job (!j)
    let saved := (CountReplay.replay (learned prior j) none q.source (job [0,2])).slot
    let some (_,last) := r.events.getLast? | throw (IO.userError "missing refusal")
    let ok := fun n => Mark.publish n false
    let four := [(false,ok 4),(true,ok 4),(false,ok 3),(true,ok 3)]
    let trace := four ++ (if j then [(false,ok 4)] else []) ++ [(j,.refuse)]
    unless s == prior && r.failed == some j && r.trace == trace &&
        a.stopped && a.published == [4,3] && saved.isSome && key a.slot == key saved &&
        !peer.stopped && peer.published == (if j then [4,3,4] else [4,3]) &&
        last.first == some 5 && last.second == some 0 && last.install.isNone &&
        (last.reports.reverse.take 8).map (·.block) == List.replicate 8 (some (original,2)) &&
        r.events.countP (·.2.second.isSome) == 1 do throw (IO.userError "terminal prefix")
    if j then compare "stop B" prior q r [1057,913,1051,1051,1189] [52,40,52,52,64]
    else compare "stop A" prior q r [903,833,897,971,1035] [44,38,44,50,56]
  let good := request clean clean
  let (next,some r) := replayPair prior good | throw (IO.userError "clean")
  unless next == ⟨3,3⟩ && r.failed.isNone &&
      (r.job false).published == [4,3,4,4] && (r.job true).published == [4,3,4,4] &&
      (r.job false).rows.filterMap (·.map Attempt.shifted) == [0,2,2,2] &&
      (r.job true).rows.filterMap (·.map Attempt.shifted) == [0,0,0,0] do
    throw (IO.userError "clean replay")
  compare "clean" prior good r [1100,880,1092,1092,1304] [46,28,46,46,64]
  let w := (frame 4).window
  let veto := change { window := {w with last := {w.last with veto := true}} }
  let retry := request (change {frame 4 with first := some 5}) veto
  let (s,some d) := replayPair next retry | throw (IO.userError "recovery")
  unless s == next && d.failed.isNone && d.trace.length == 8 &&
      d.trace[4]? == some (false,.publish 4 true) && d.trace[5]? == some (true,.publish 4 true) &&
      (d.job false).published == oracle clean && (d.job true).published == oracle clean do
    throw (IO.userError "retry order")
  compare "retry" next retry d [1288,1280,1492,1492,1704] [60,60,78,78,96]
  let bad := fun x => change {window := {w with last := x}}
  for b in [bad {w.last with source := original.dropLast},bad {w.last with live := true},
      bad {w.last with fuel := 1},bad {w.last with offer := some ([0x13,0x25,0x85,0],1)},
      bad {w.last with offer := some (target,2)},{clean with bodyBudget := 127},
      {clean with revision := 2},job [],job (List.range 17),job [0,0]] do
    for q in [request fault b,request b clean] do
      let (v,log) := replayPair prior q
      unless v == prior && log.isNone do throw (IO.userError "unexpected dispatch")
  for src in [encode 8,encode 7 ++ [0]] do
    let (v,log) := replayPair prior {good with source := src}
    unless v == prior && log.isNone do throw (IO.userError "wrong intent or trailing byte")
  -- All 32 refusal positions, including first A and final B.
  let full := job (List.range 16)
  for i in List.range 32 do
    let j := i % 2 == 1
    let b := {full with frames := full.frames.set (i/2) (atFault (i/2))}
    let q := if j then request full b else request b full
    let (v,some log) := replayPair prior q | throw (IO.userError "maximum")
    unless v == prior && log.failed == some j && log.events.length == i+1 &&
        (log.job false).published == (oracle full).take ((i+1)/2) &&
        (log.job true).published == (oracle full).take (i/2) do
      throw (IO.userError s!"failed grant {i}")

end RecompileRV64PredicateInterleaveTests

def main := RecompileRV64PredicateInterleaveTests.check
