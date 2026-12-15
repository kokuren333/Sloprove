import AxiomLang.RecompilePareto

/-! Ordered batch reduction for offline validation under one fixed contract. -/

namespace Recompile.Pareto

variable {α : Type} {n : Nat}

/-- Collect every local survivor in original order. Keep ties and repeated
occurrences. The batches must belong to the same immutable evaluation. -/
def collect (check : α → Option (Cost n)) (batches : List (List α)) : List α :=
  batches.flatMap (frontier check)

/-- Revalidate at the merge. No supplied scores or runtime preference. -/
def partitioned (check : α → Option (Cost n)) (batches : List (List α)) : List α :=
  frontier check (collect check batches)

end Recompile.Pareto
