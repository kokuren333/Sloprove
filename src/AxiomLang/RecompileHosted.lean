import AxiomLang.RecompileNeural

/-! # Isolated hosted invocation of a lifted exact layer

One immutable request, one private tentative output, at most one retry.
The execution allowance counts VM instructions separately from preflight.
-/

open AxiomVM

namespace Recompile.Hosted

structure Policy where
  slots : Nat
  magnitude : Nat
  allowance : Nat
  canRead : Bool
  canPublish : Bool
  canReplace : Bool
  canRetry : Bool
  observeSteps : Bool

abbrev Job := List Bool × Nat
abbrev Reply := Int × Nat
abbrev Journal := List Reply

def fits (c : Policy) (s : List Value) : Bool :=
  decide (s.length ≤ c.slots) && s.all fun
    | .int i => decide (i.natAbs ≤ c.magnitude)
    | .bool _ => true
    | .nat _ => false

/-- Check even the discarded arm of the eager select. -/
def probe (c : Policy) (x : Int) : Nat → List Instr → List Value → Option Reply
  | f, [], s => if fits c s then
      match s with
      | [.int v] => some (v,f)
      | _ => none
    else none
  | f+1, i :: rest, s =>
    if fits c s then
      match step c.slots [.int x] i s with
      | .ok next => probe c x f rest next
      | .error _ => none
    else none
  | 0, _ :: _, _ => none

def inspect (c : Policy) (x : Int) (j : Job) : Option Reply :=
  (decodeCode j.1).bind fun ops => probe c x j.2 ops []

/-- A refused reference never grants permission for a different job. -/
def reference (c : Policy) (x : Int) (j : Job) : Option Reply := do
  guard (c.canRead ∧ c.canPublish ∧ 21 ≤ c.allowance ∧ 5 ≤ c.slots ∧ 21 ≤ j.2)
  guard (x.natAbs ≤ c.magnitude)
  let _ ← Neural.lift j.1
  inspect c x j

/-- Require the entire certified rewrite and check the proposed bytes
independently at this input. Reserve the full late-veto path up front. -/
def eligible (c : Policy) (x : Int) (j p : Job) (r : Reply) : Bool :=
  if c.canReplace ∧ c.canRetry ∧ c.observeSteps = false ∧ 31 ≤ c.allowance then
    if (p.1.take 257).length ≤ 256 then
      if Neural.recompile c.slots j.2 j.1 = some p then decide (inspect c x p = some r)
      else false
    else false
  else false

structure Receipt where
  journal : Journal
  spent : Nat
deriving DecidableEq, Repr

/-- Start from the supplied snapshot and charge actual fuel consumed. -/
def stage (c : Policy) (x : Int) (j : Job) (snap : Receipt) : Option Receipt := do
  let ops ← decodeCode j.1
  match exec c.slots [.int x] j.2 ops [] with
  | .cont [.int v] k => some ⟨(v,k) :: snap.journal, snap.spent + (j.2 - k)⟩
  | _ => none

/-- A veto is sampled only after private execution. Restore the journal,
retain the spent work and run the checked reference from scratch. -/
def dispatch (c : Policy) (x : Int) (j p : Job) (old : Journal) (veto : Bool) :
    Option Receipt := do
  let r ← reference c x j
  if eligible c x j p r then
    let tentative ← stage c x p ⟨old,0⟩
    if veto then stage c x j { tentative with journal := old } else some tentative
  else stage c x j ⟨old,0⟩

end Recompile.Hosted
