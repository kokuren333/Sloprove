import AxiomProofs.RecompilePartition
import AxiomProofs.RecompileWindow

open Recompile Recompile.Pareto Recompile.Wasm Recompile.Wasm.Wide

namespace RecompilePartitionTests

-- Synthetic Window.review workloads. Only fetch with full fallback is
-- in the family. The independent replay checks every (UTF-8 bytes, messages)
-- measurement by slot index. Never reuse a summary under a changed table.
private abbrev Table := List (Nat × Nat)
private def edits : Table :=
  [(9054,71),(8232,65),(7915,63),(7915,63),(7712,61),(7238,59),
   (7238,59),(7238,59),(7238,59),(7238,59),(6633,57)]
private def history : Table :=
  [(12576,70),(11554,68),(10632,66),(9697,64),(8774,62),(7754,60),
   (6745,58),(5838,56),(4928,54),(3901,52),(2988,50)]

private def score (table : Table) (slots : Nat) : Option (Cost 3) := do
  guard (slots ≤ 10)
  let (bytes, messages) ← table[slots]?
  return fun i => match i.val with
    | 0 => slots
    | 1 => bytes
    | _ => messages

private def batches := [[0,1,2,3],[],[4,5,6,7,8,9],[10]]
private def survivors := [0,1,2,4,5,10]

#guard partitioned (score edits) batches == survivors
#guard partitioned (score history) batches == List.range 11
#guard frontier (score history) (collect (score edits) batches) == survivors
#guard partitioned (score edits) [[11],[],[12]] == []
#guard partitioned (score (edits.take 2)) [[2]] == []
#guard partitioned (score edits) [[2,3,2],[2]] == [2,2,2]
#guard partitioned (score edits) [[3],[2]] == [2]

-- Independent owned Wide modules. Each feasible offer has three spare steps.
private def req (x : Int) (xs : List Int) : Request :=
  let t := xs.foldl (fun a b => IntSum.add a (.lit b)) (.lit x)
  (frame (body t), 2 * xs.length + 4)

private def ref := req (-25) [-25,-25,0,0,0,0]
private def a := req (-75) [75,-75,75,-75]
private def b := req (-25) [-25,-25,0,0,0]
private def c := req (-100) [100,-100,75,-50]
private def tie := req (-100) [100,-100,80,-55]
private def peak := req (-100) [-50,75]
private def check := offline ⟨2,127,true,false⟩ ref

private def heads {α : Type} {n : Nat} (f : α → Option (Cost n)) (bs : List (List α)) :=
  frontier f (bs.filterMap (first? f))

#guard partitioned check [[a,b],[c]] == [b,c]
#guard heads check [[a,b],[c]] == [c]
#guard partitioned check [[c],[a,b]] == [c,b]
#guard partitioned check [[peak,a,b],[],[c,tie,b]] == [b,c,tie,b]
#guard partitioned (replacement ⟨2,127,true,false⟩ ref) [[a,b],[c]] == []

-- Bit i starts a new batch after slot i. Exhaust all contiguous cuts.
private def cuts (mask : Nat) : List (List Nat) :=
  (List.range 10).foldr (fun i acc =>
    if mask.testBit i then [i] :: acc else
      match acc with
      | [] => [[i]]
      | g :: gs => (i :: g) :: gs) [[10]]

private def report (table : Table) : IO Unit := do
  let f := score table
  IO.println s!"{table.map fun p => [p.1,p.2]}"
  for mask in List.range 1024 do
    let bs := cuts mask
    let summary := collect f bs
    let merged := partitioned f bs
    unless bs.flatten == List.range 11 && merged == frontier f bs.flatten do
      throw (IO.userError "partition")
    IO.println s!"[{summary},{merged},{heads f bs}]"

end RecompilePartitionTests

open RecompilePartitionTests

def main : IO Unit := do
  let rows := [ref,a,b,c,tie,peak]
  let pool := [[peak,a,b],[],[c,tie,b]]
  IO.println s!"[{rows.map Prod.fst},{rows.map Prod.snd},{(partitioned check pool).map rows.idxOf}]"
  report edits
  report history
