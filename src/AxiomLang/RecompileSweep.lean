import AxiomLang.RecompilePrefix

/-! # Automatic folding of closed integer sums in straight-line VM code -/

open AxiomVM

namespace Recompile

/-- Predicted height conditional on a successful step. A trap ends execution. -/
def nextHeight (h : Nat) : Instr → Nat
  | .pushNat _ | .pushInt _ | .pushBool _ | .load _ => h + 1
  | .select => h - 2
  | .add | .sub | .mul | .lt | .eqNat => h - 1

/-- The newest pending sum is on top, so emit it last. -/
def emitSums (pending : List IntSum) : List Instr :=
  pending.reverse.map fun t => .pushInt (t.source.eval .nil)

def flushSums (pending : List IntSum) (tail : List Instr × Nat) : List Instr × Nat :=
  (emitSums pending ++ tail.1, tail.2 + pending.length)

/-- Scan within the original fuel window. Only defer steps whose results
fit. Flush before opaque instructions, including any potentially overflowing
push. Charge one target step per emitted push or retained instruction. -/
def sweep (m : Nat) : Nat → Nat → List Instr → List IntSum → List Instr × Nat
  | _, fuel, [], p => flushSums p ([], fuel)
  | _, 0, i :: rest, p => flushSums p (i :: rest, 0)
  | h, fuel + 1, i :: rest, p =>
    let h' := nextHeight h i
    match (if h' ≤ m then IntSum.readOp i p else none) with
    | some q => sweep m h' fuel rest q
    | none =>
      let out := sweep m h' fuel rest []
      flushSums p (i :: out.1, out.2 + 1)

/-- Decode the entire input, even beyond the executable fuel window.
The returned fuel is part of the result for the given stack limit. -/
def optimizeAll (maxStack fuel : Nat) (bits : List Bool) : Option (List Bool × Nat) :=
  (decodeCode bits).map fun code =>
    let out := sweep maxStack 0 fuel code []
    (encodeCode out.1, out.2)

end Recompile
