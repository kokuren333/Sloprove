import Intent
import AxiomLang.Surface

open AxiomLang Recompile Recompile.RV64

namespace Alerts

structure Plan where
  slots : List Form
  nonempty : 0 < slots.length
  bounded : slots.length ≤ 8

def Plan.atIndex (p : Plan) (i : Nat) : Form :=
  p.slots[i % p.slots.length]'(Nat.mod_lt i p.nonempty)

def cutoff : Mask := ⟨7, rfl⟩

abbrev Predicate := Expr [.int] .bool

/-- One versioned spelling of a three-node Raw tree. No recursive parser. -/
def decodeCut (s : String) : Option Int := do
  guard (s.utf8ByteSize = 14)
  let ["1", "i64", "bool", test] := s.splitOn ":" | none
  let ["x", digit] := test.splitOn "<" | none
  let k ← digit.toInt?
  guard (toString k = digit)
  return k

def inferTest (k : Int) : Option Predicate :=
  expect .bool (infer [.int] (.lt (.var 0) (.litInt k)))

/-- Lower only the inferred comparison. The fixed requirement is independent
of both the candidate's type and the representable immediate range. -/
def prepare (s : String) : Option (Predicate × Mask) := do
  let k ← decodeCut s
  let e ← inferTest k
  let .lt (.var 0) (.litInt n) := e.erase | none
  guard (n = 7)
  let m ← Mask.ofCut n
  return (e, m)

def evalTest (e : Predicate) (x : Reg) : Bool :=
  e.eval (.cons x.toInt .nil)

/-- Only the predicate words, excluding caller, return and dispatch. -/
def charge (p : Plan) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n+1 => cost (p.atIndex i) + charge p (i+1) n

/-- Fresh calls, with arbitrary dead scratch on each entry. -/
def run (p : Plan) (scratch : Nat → Reg) : Nat → List Reg → Option Nat
  | _, [] => some 0
  | i, x :: xs => do
    let f := p.atIndex i
    let (bit, _, 0) ← exec (emit cutoff f) (cost f) x (scratch i) | none
    let n ← run p scratch (i + 1) xs
    return bit.toNat + n

end Alerts
