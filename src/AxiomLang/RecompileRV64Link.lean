import AxiomLang.RecompileRV64

/-! # Linking owned threshold blocks to bounded straight-line RV64I callers -/

open Recompile.Wasm (Bytes)

namespace Recompile.RV64.Link

/-- Observe both registers and spare fuel. A failed probe rejects the caller.
For this grammar success depends only on the bytes and fuel. -/
def inspect (tail : Bytes) (n : Nat) : Option Bool :=
  let first := exec tail n 0 0
  if first.isSome then
    some (decide (first = exec tail n 0 2 ∧ exec tail n 1 0 = exec tail n 1 2))
  else none

/-- Link a fresh image. The original prefix and the whole continuation must
fit before any reduction. Preserve the continuation's entry fuel. -/
def link (block tail : Bytes) (fuel : Nat) : Option (Bytes × Nat) := do
  guard ((tail.take 33).length ≤ 32)
  let (p,f) ← lift block
  guard (cost f ≤ fuel)
  let n := fuel - cost f
  let free ← inspect tail n
  let g := if free then Form.single else f
  return (emit p g ++ tail, n + cost g)

end Recompile.RV64.Link
