import Max8Spec
import AxiomVM.Encoding

namespace Max8

open AxiomLang AxiomVM

def node : Expr [.int, .int] .int :=
  let a := Expr.var .zero
  let b := Expr.var (.succ .zero)
  .ite (.lt a b) b a

def compareVM (x y : Int) : Option Int := do
  let code ← compile node
  let .inl (.ok (.int z)) ← runEncoded 3 6 [.int x, .int y] (encodeCode code) | none
  return z

-- Each internal node starts with a fresh two-slot environment and empty stack.
def Tree.run (w : Window) : Tree → Option Int
  | .slot i => some (w i)
  | .join l r => do compareVM (← l.run w) (← r.run w)

end Max8
