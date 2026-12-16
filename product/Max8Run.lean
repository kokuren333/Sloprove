import Max8Proof
import Lean.Data.Json

open Lean Max8

private def render : Tree → Json
  | .slot i => toJson i.val
  | .join a b => Json.arr #[render a, render b]

private def replay (line : String) : Option (Int × Int) := do
  let xs ← (line.trimAscii.toString.splitOn " ").mapM String.toInt?
  guard (xs.all fun x => -2147483648 ≤ x && x ≤ 2147483647)
  if h : xs.length = 8 then
    let w : Window := fun i => xs.get (i.cast h.symm)
    return (← reference.run w, ← balanced.run w)
  else none

-- Internal input from the bounded launcher, one window per line.
def main (args : List String) : IO UInt32 := do
  let [count] := args | return 2
  let some n := count.toNat? | return 2
  unless 1 ≤ n && n ≤ 1025 do return 2
  let input ← IO.getStdin
  let mut results := #[]
  for _ in [:n] do
    let some pair := replay (← input.getLine) | return 2
    results := results.push pair
  let some code := AxiomVM.compile node | return 2
  IO.println (Json.mkObj [("reference", render reference), ("balanced", render balanced),
    ("vm_bits", toJson (AxiomVM.encodeCode code).length), ("results", toJson results)]).compress
  return 0
