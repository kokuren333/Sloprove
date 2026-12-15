import AxiomLang.RecompilePool
import AxiomLang.RecompileHosted

/-! # Fresh hosted calls for two-input integer max pooling -/

open AxiomVM Recompile.Pool Recompile.Hosted

namespace Recompile.PoolHosted

/-- Absolute integer magnitudes on the VM stack, including discarded arms. -/
def peak (l : Form) (x y : Int) : Nat :=
  let inputsMax := max x.natAbs y.natAbs
  match l with
  | .direct => inputsMax
  | _ => max inputsMax (x-y).natAbs

/-- Specialized prefix monitor. No VM steps are needed for preflight. -/
def probe (c : Policy) (x y : Int) (l : Form) (fuel : Nat) : Bool :=
  match l with
  | .direct => decide (3 ≤ c.slots ∧ 6 ≤ fuel ∧ peak l x y ≤ c.magnitude)
  | _ => decide (4 ≤ c.slots ∧ 10 ≤ fuel ∧ peak l x y ≤ c.magnitude)

/-- Return the certified job only after admitting the reference. The two
residual orientations have identical limits. Keep this result private. -/
def reference (c : Policy) (x y : Int) (j : Job) : Option Job :=
  if c.canRead && c.canPublish && decide (10 ≤ c.allowance) then
    if probe c x y .skipY j.2 then recompile c.slots j.2 j.1 else none
  else none

/-- A successful reference check already implies the direct peak bound.
Bound the supplied stream before comparing it with the certified job. -/
def accept (c : Policy) (p expected : Job) : Bool :=
  c.canReplace && c.canRetry && !c.observeSteps && decide (16 ≤ c.allowance) &&
    decide ((p.1.take 31).length ≤ 30) && decide (p = expected)

def eligible (c : Policy) (x y : Int) (j p : Job) : Bool :=
  (reference c x y j).any (accept c p)

/-- Re-decode the actual staged stream and bill only consumed fuel. -/
def stage (c : Policy) (x y : Int) (j : Job) (snap : Receipt) : Option Receipt := do
  let ops ← decodeCode j.1
  match exec c.slots (values x y) j.2 ops [] with
  | .cont [.int v] k => some ⟨(v,k) :: snap.journal, snap.spent + (j.2-k)⟩
  | _ => none

/-- A late veto discards only the tentative journal. A refused reference
leaves the caller's snapshot untouched and grants no execution. -/
def dispatch (c : Policy) (x y : Int) (j p : Job) (old : Journal) (veto : Bool) :
    Option Receipt := do
  let expected ← reference c x y j
  if accept c p expected then
    let trial ← stage c x y p ⟨old,0⟩
    if veto then stage c x y j { trial with journal := old } else some trial
  else stage c x y j ⟨old,0⟩

end Recompile.PoolHosted
