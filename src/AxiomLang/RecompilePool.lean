import AxiomVM.Encoding

/-! # Two-input max pooling on exact integers -/

open AxiomLang AxiomVM

namespace Recompile.Pool

abbrev Term := Expr [.int, .int] .int
def inputs (x y : Int) : Env [.int, .int] := .cons x (.cons y .nil)
def values (x y : Int) : List Value := [.int x, .int y]

/-- The sole required output of the graph. -/
def pool (x y : Int) : Int := max x y

inductive Form where
  | skipY | skipX | direct
deriving DecidableEq

def residual (a b : Term) : Term :=
  .add (.ite (.lt a b) (.litInt 0) (.sub a b)) b

def source : Form → Term
  | .skipY => residual (.var .zero) (.var (.succ .zero))
  | .skipX => residual (.var (.succ .zero)) (.var .zero)
  | .direct => .ite (.lt (.var .zero) (.var (.succ .zero))) (.var (.succ .zero)) (.var .zero)

/-- All integer arithmetic trees with any number of comparison gates. -/
inductive Tree : Term → Prop where
  | x : Tree (.var .zero)
  | y : Tree (.var (.succ .zero))
  | lit (n : Int) : Tree (.litInt n)
  | add {a b} : Tree a → Tree b → Tree (.add a b)
  | sub {a b} : Tree a → Tree b → Tree (.sub a b)
  | mul {a b} : Tree a → Tree b → Tree (.mul a b)
  | gate {a b t e} : Tree a → Tree b → Tree t → Tree e → Tree (.ite (.lt a b) t e)

def block (i j : Nat) : List Instr :=
  [.load i, .load j, .lt, .pushInt 0, .load i, .load j, .sub, .select, .load j, .add]

def code : Form → List Instr
  | .skipY => block 0 1
  | .skipX => block 1 0
  | .direct => [.load 0, .load 1, .lt, .load 1, .load 0, .select]

def bits (l : Form) := encodeCode (code l)

def lift (bs : List Bool) : Option Form := do
  guard ((bs.take 51).length ≤ 50)
  let ops ← decodeCode bs
  if ops = code .skipY then return .skipY
  if ops = code .skipX then return .skipX
  none

/-- Empty stack and two integer slots. Refusal authorizes neither execution. -/
def recompile (slots fuel : Nat) (bs : List Bool) : Option (List Bool × Nat) := do
  guard (4 ≤ slots ∧ 10 ≤ fuel)
  let _ ← lift bs
  return (bits .direct, fuel - 4)

end Recompile.Pool
