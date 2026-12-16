import Max8Proof
import Lean.Data.Json

open Lean Max8

private def render : Tree → Json
  | .slot i => toJson i.val
  | .join a b => Json.arr #[render a, render b]

private def replay (line : String) (trees : List Tree) : Option (List Int) := do
  let xs ← (line.trimAscii.toString.splitOn " ").mapM String.toInt?
  guard (xs.all fun x => -2147483648 ≤ x && x ≤ 2147483647)
  if h : xs.length = 8 then
    let w : Window := fun i => xs.get (i.cast h.symm)
    trees.mapM (fun t => t.run w)
  else none

-- Internal input from the bounded launcher, one window per line.
def main (args : List String) : IO UInt32 := do
  let count :: flags := args | return 2
  unless flags == [] || flags == ["--sse2"] do return 2
  let variants := [("reference", reference), ("balanced", balanced)] ++
    (if flags.isEmpty then [] else [("sse2", sse2)])
  let some n := count.toNat? | return 2
  unless 1 ≤ n && n ≤ 1025 do return 2
  let input ← IO.getStdin
  let mut results := #[]
  for _ in [:n] do
    let some row := replay (← input.getLine) (variants.map Prod.snd) | return 2
    results := results.push row
  let some code := AxiomVM.compile node | return 2
  let shapes := variants.map fun (name, tree) => (name, render tree)
  IO.println (Json.mkObj (shapes ++ [("vm_bits", toJson (AxiomVM.encodeCode code).length),
    ("results", toJson results)])).compress
  return 0
