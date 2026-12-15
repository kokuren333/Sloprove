import AxiomLang.RecompileWasmSelect

/-! # Finite Pareto fronts after independent validation -/

namespace Recompile.Pareto

/-- Fix the units and contract once per pool. Minimize each coordinate,
using a negated score for a maximization objective. -/
abbrev Cost (n : Nat) := Fin n → Int

variable {α : Type} {n : Nat}

/-- Weak improvement in all coordinates, strict improvement in some. -/
def dominates (a b : Cost n) : Bool :=
  decide (∀ i, a i ≤ b i) && decide (∃ i, a i < b i)

/-- The checker owns all hard constraints and computes the complete vector.
A refusal or missing required metric returns none. Cache only successes. -/
def validated (check : α → Option (Cost n)) (pool : List α) : List (α × Cost n) :=
  pool.filterMap fun x => (check x).map fun cost => (x, cost)

/-- Preserve input order and ties. No choice of runtime policy here. -/
def frontier (check : α → Option (Cost n)) (pool : List α) : List α :=
  let ok := validated check pool
  (ok.filter fun x => !(ok.any fun y => dominates y.2 x.2)).map Prod.fst

/-- Optional first-in-input preference for an already fixed contract. -/
def first? (check : α → Option (Cost n)) (pool : List α) : Option α :=
  (frontier check pool).head?

open Wasm.Wide

/-- Complete module bytes and assigned VM fuel, minimized independently. -/
def costs (p : Request) : Cost 2 :=
  fun i => if i.val = 0 then p.1.length else p.2

/-- Offline comparison of smaller modules under one successful reference
replay. Enforce a nonincreasing fuel budget. Confers no execution rights. -/
def offline (c : Contract) (ref : Request) : Request → Option (Cost 2) :=
  if c.allowReplacement && !c.observeSteps then
    match monitor c ref with
    | none => fun _ => none
    | some r => fun p =>
      if p.2 ≤ ref.2 && monitor c p == some r && p.1.length < ref.1.length then
        some (costs p)
      else none
  else fun _ => none

/-- Separate replacement query with all original checks including the
36-byte cap. An empty result gives no permission to run the reference. -/
def replacement (c : Contract) (ref p : Request) : Option (Cost 2) :=
  if accepts c ref p then some (costs p) else none

end Recompile.Pareto
