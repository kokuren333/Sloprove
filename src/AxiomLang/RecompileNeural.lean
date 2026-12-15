import AxiomVM.Encoding
import Init.Data.Rat.Lemmas

/-! # Exact duplicate ReLU units with a shared output scale

The VM computes an integer numerator. The caller retains the positive
denominator. No rounding or conversion to floating point occurs here.
-/

open AxiomLang AxiomVM

namespace Recompile.Neural

inductive Layer where
  | single (w : Int)
  | twin (a b : Int)
deriving DecidableEq

def scale (d : Nat) (n : Int) : Rat := (n : Rat) / ((d + 1 : Nat) : Rat)

def relu (t x : Int) : Int := if x < t then 0 else x - t

/-- Exact scalar readout with one or two columns in the output matrix. -/
def score (l : Layer) (d : Nat) (h : Rat) : Rat :=
  match l with
  | .single w => h * scale d w
  | .twin a b => h * scale d a + h * scale d b

def neuron (t w : Int) : Expr [.int] .int :=
  .mul (.ite (.lt (.var .zero) (.litInt t)) (.litInt 0)
    (.sub (.var .zero) (.litInt t))) (.litInt w)

def source (t : Int) : Layer → Expr [.int] .int
  | .single w => neuron t w
  | .twin a b => .add (neuron t a) (neuron t b)

def block (t w : Int) : List Instr :=
  [.load 0, .pushInt t, .lt, .pushInt 0, .load 0, .pushInt t, .sub, .select,
    .pushInt w, .mul]

def code (t : Int) : Layer → List Instr
  | .single w => block t w
  | .twin a b => block t a ++ block t b ++ [.add]

def bits (t : Int) (l : Layer) := encodeCode (code t l)

def suggest (ops : List Instr) : Option (Int × Int × Int) :=
  match ops[1]?, ops[8]?, ops[18]? with
  | some (Instr.pushInt t), some (Instr.pushInt a), some (Instr.pushInt b) => some (t,a,b)
  | _, _, _ => none

/-- Check every instruction, including all four threshold occurrences.
Correctness of acceptance does not depend on the proposal algorithm. -/
def lift (bs : List Bool) : Option (Int × Int × Int) := do
  guard ((bs.take 257).length ≤ 256)
  let ops ← decodeCode bs
  let (t,a,b) ← suggest ops
  guard (ops = code t (.twin a b))
  return (t,a,b)

/-- Offline, empty stack, one integer input. Refusal gives no authority
to execute either artifact. The original invocation must fit first. -/
def recompile (slots fuel : Nat) (bs : List Bool) : Option (List Bool × Nat) := do
  guard (5 ≤ slots ∧ 21 ≤ fuel)
  let (t,a,b) ← lift bs
  return (bits t (.single (a+b)), fuel - 11)

end Recompile.Neural
