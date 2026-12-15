import AxiomLang.RecompileSweep

/-! # Entry-time admission for closed AxiomVM sums

A pure hosted model. Only the reference is replayed. A proposal must be
exactly the independently reconstructed literal with translated fuel.
-/

open AxiomVM

namespace Recompile

structure Contract where
  maxStack : Nat
  maxAbs : Nat
  allowReplacement : Bool
  observeSteps : Bool

def sumOp : Instr → Bool
  | .pushInt _ | .add => true
  | _ => false

/-- Check every integer on the operand stack at an instruction boundary. -/
def inRange (limit : Nat) (s : List Value) : Bool :=
  s.all fun
    | .int n => decide (n.natAbs ≤ limit)
    | _ => false

/-- Successful replay certifies a singleton result and reports spare fuel.
Refusal includes malformed stacks, traps, exhaustion and unsupported effects. -/
def replay (c : Contract) : Nat → List Instr → List Value → Option (Int × Nat)
  | fuel, [], [.int v] => if v.natAbs ≤ c.maxAbs then some (v, fuel) else none
  | fuel + 1, i :: rest, s =>
    if sumOp i && inRange c.maxAbs s then
      match step c.maxStack [] i s with
      | .ok next => replay c fuel rest next
      | .error _ => none
    else none
  | _, _, _ => none

abbrev Invocation := List Bool × Nat

def checkedSum (c : Contract) (p : Invocation) : Option (Int × Nat) :=
  (decodeCode p.1).bind fun code => replay c p.2 code []

def literal (v : Int) (spare : Nat) : Invocation :=
  (encodeCode [.pushInt v], spare + 1)

/-- Falling back retains the original invocation, including its checks.
No permission to bypass a failed range check is conferred by fallback. -/
def chooseSum (c : Contract) (ref proposal : Invocation) : Invocation :=
  if c.allowReplacement && !c.observeSteps && proposal.1.length < ref.1.length then
    match checkedSum c ref with
    | some (v, k) => if proposal = literal v k then proposal else ref
    | none => ref
  else ref

end Recompile
