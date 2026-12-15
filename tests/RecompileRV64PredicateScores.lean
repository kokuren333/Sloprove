import AxiomProofs.RecompileRV64PredicateScores

open Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Predicate.CountReplay.Learning
open Recompile.RV64.Adaptive (fixture original target)
open Recompile.RV64.Adaptive.Rolling (Mode Cache)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning (observe)
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery (calls)

namespace RecompileRV64PredicateScoresTests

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

private def failed (r : Run) (m : Mode) : Bool :=
  let saved := (CountReplay.replay m none train.source (job [0,2])).slot
  match r.rows[2]? with
  | some (some a) =>
    r.stopped && r.published == [4,3] && r.rows.length == 3 &&
      a.first == some 5 && a.second == some 0 && a.install.isNone &&
      saved.isSome && key r.slot == key saved &&
      (a.reports.reverse.take 8).map (·.block) == List.replicate 8 (some (original,2))
  | _ => false

private def denied (s : Scores) (q : Request) :=
  let (next,audit) := step s q
  s == next && audit.isNone

private def oracle (b : Batch) :=
  b.frames.map fun f => (f.window.samples.filter fun x => x.toInt ≤ 6).length

private def compare (label : String) (old : Scores) (q : Request) (r : Audit)
    (expectedUnits expectedWords : List Nat) : IO Unit := do
  let some p := preparePair q | throw (IO.userError "preflight")
  let body := fun x => Recompile.RV64.Adaptive.Schedule.words (calls x)
  let words := fun z : Audit => body z.left + (z.right.map body).getD 0
  let learned := training rates r + cost rates q (choose old.left) (choose old.right) r
  let mut units := [learned]
  let mut sizes := [words r]
  for (a,b) in [(Mode.rolling,Mode.rolling),(.rolling,.compact),(.compact,.rolling),(.compact,.compact)] do
    let fixed := execute a b p
    unless observe fixed == observe r do throw (IO.userError "different effects")
    units := units ++ [cost rates q a b fixed]
    sizes := sizes ++ [words fixed]
  unless units == expectedUnits && sizes == expectedWords do
    throw (IO.userError s!"{label} accounting {units} {sizes}")
  IO.println s!"{label} units {units} body {sizes}"

def check : IO Unit := do
  let (prior,some learned) := step cold train | throw (IO.userError "training")
  let some trained := learned.right | throw (IO.userError "missing training")
  unless learned.left.published == oracle train.left && trained.published == oracle train.right &&
      prior == ⟨1,15⟩ && learned.update == some prior &&
      choose 11 == .rolling && choose 12 == .compact do throw (IO.userError "score")
  compare "train" cold train learned [1722,1714,2814,1870,2970] [49,49,139,62,152]
  let left := request fault clean
  let (s,some a) := step prior left | throw (IO.userError "first failure")
  unless failed a.left .rolling && a.right.isNone && a.update.isNone && s == prior do
    throw (IO.userError "first prefix")
  compare "stop A" prior left a [577,571,571,709,709] [28,28,28,40,40]
  let right := request clean fault
  let (t,some b) := step s right | throw (IO.userError "second failure")
  let some stopped := b.right | throw (IO.userError "missing second job")
  unless b.left.published == [4,3,4,4] && failed stopped .compact &&
      b.update.isNone && t == prior do throw (IO.userError "partial score")
  compare "stop B" s right b [1113,969,1107,1181,1319] [54,42,54,60,72]
  let w := (frame 6).window
  let q := w.last
  for bad in [{q with source := original.dropLast},{q with live := true},{q with fuel := 1},
      {q with offer := some ([0x13,0x25,0x85,0],1)},{q with offer := some (target,2)}] do
    let last : Frame := { window := { w with last := bad } }
    let malformed := { clean with frames := [frame 0,frame 2,frame 4,last] }
    unless denied t (request fault malformed) && denied t (request malformed clean) do
      throw (IO.userError "fourth frame")
  let cross := change {window := { (frame 4).window with stream := 2 }}
  for bad in [cross,{clean with bodyBudget := 127},{clean with revision := 2},job [],job [1],
      job [0,2,1],job [0,0],job [0,3],job [0,4,5,6,7],job (List.range 17)] do
    unless denied t (request clean bad) do throw (IO.userError "shape or budget")
  unless denied t {left with source := encode 8} && denied t {left with source := encode 7 ++ [0]} do
    throw (IO.userError "intent")
  let good := request clean clean
  let (next,some c) := step t good | throw (IO.userError "resume")
  let some done := c.right | throw (IO.userError "second completion")
  unless c.left.published == [4,3,4,4] && done.published == [4,3,4,4] &&
      c.update == some next && next == ⟨3,3⟩ &&
      (c.left.rows.filterMap id).map Attempt.shifted == [0,2,2,2] &&
      (done.rows.filterMap id).map Attempt.shifted == [0,0,0,0] do
    throw (IO.userError "learned selection")
  compare "clean" t good c [1072,852,1064,1064,1276] [46,28,46,46,64]
  let v := (frame 4).window
  let veto := change { window := {v with last := {v.last with veto := true}} }
  let retry := request (change {frame 4 with first := some 5}) veto
  let (last,some d) := step next retry | throw (IO.userError "retry")
  let some recovered := d.right | throw (IO.userError "veto")
  for r in [d.left,recovered] do
    unless r.published == [4,3,4,4] && (r.rows.filterMap id).countP (·.second.isSome) == 1 do
      throw (IO.userError "double effect")
  unless last == next && d.update == some last do throw (IO.userError "retry score")
  compare "retry" next retry d [1260,1252,1464,1464,1676] [60,60,78,78,96]

end RecompileRV64PredicateScoresTests

def main := RecompileRV64PredicateScoresTests.check
