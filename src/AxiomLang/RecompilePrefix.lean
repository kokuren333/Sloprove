import AxiomVM.Encoding

/-! # Lifting an instruction prefix into a closed integer expression

The caller chooses the cut in decoded instructions. The result pairs the
serialized program with the fuel to use for this particular invocation.
-/

open AxiomVM AxiomLang

namespace Recompile

/-- The literal and addition fragment of closed integer expressions. -/
inductive IntSum where
  | lit (n : Int)
  | add (left right : IntSum)

namespace IntSum

def source : IntSum → Expr [] .int
  | .lit n => .litInt n
  | .add l r => .add l.source r.source

def lower : IntSum → List Instr
  | .lit n => [.pushInt n]
  | .add l r => l.lower ++ r.lower ++ [.add]

def adds : IntSum → Nat
  | .lit _ => 0
  | .add l r => l.adds + r.adds + 1

/-- The left result occupies a slot while the right subtree runs. -/
def depth : IntSum → Nat
  | .lit _ => 1
  | .add l r => max l.depth (r.depth + 1)

def readOp : Instr → List IntSum → Option (List IntSum)
  | .pushInt n, stack => some (.lit n :: stack)
  | .add, r :: l :: stack => some (.add l r :: stack)
  | _, _ => none

def scan : List Instr → List IntSum → Option (List IntSum)
  | [], stack => some stack
  | i :: rest, stack => (readOp i stack).bind (scan rest)

def liftCode (code : List Instr) : Option IntSum :=
  match scan code [] with
  | some [t] => some t
  | _ => none

end IntSum

/-- Require enough resources for the original prefix. Passing the saved
fuel to the suffix could change whether it traps or finishes. -/
def optimizePrefix (n maxStack fuel : Nat) (bits : List Bool) :
    Option (List Bool × Nat) :=
  (decodeCode bits).map fun code =>
    match IntSum.liftCode (code.take n) with
    | some t =>
        if n ≤ code.length ∧ t.depth ≤ maxStack ∧ n ≤ fuel then
          (encodeCode (.pushInt (t.source.eval .nil) :: code.drop n), fuel - 2 * t.adds)
        else (bits, fuel)
    | none => (bits, fuel)

end Recompile
