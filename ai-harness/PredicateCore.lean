import AxiomProofs.RecompileRV64

/-! Offline fixture only. Input is data on stdin, never Lean source. -/
open AxiomLang Recompile Recompile.RV64

namespace Predicate

def cuts : List Int := [-64, -23, -1, 0, 7, 12, 63]
def stream : List Int := [-2147483648, -1, 0, 6, 7, 8, 2147483647]

def shape (compact : Bool) : String × String :=
  if compact then ("1:i32->bool:x<", "") else ("1:i32->bool:lt(var(0),litInt(", "))")

def source (compact : Bool) (k : Int) : String :=
  let (pre, post) := shape compact
  pre ++ toString k ++ post

-- Exact round trip rules out alternate spellings, whitespace and extra terms.
def decode (compact : Bool) (s : String) : Option Raw := do
  guard (s.utf8ByteSize ≤ 48)
  let (pre, post) := shape compact
  let k ← ((s.drop pre.length).dropEnd post.length).toString.toInt?
  guard (-2147483648 ≤ k ∧ k < 2147483648 ∧ s = source compact k)
  return .lt (.var 0) (.litInt k)

-- Owned by this fixture. Bump independently of either source or plan syntax.
def currentPolicy : Nat := 2

structure Artifact where
  policy : Nat
  compact : Bool
  text : String
  pair : Wasm.Bytes
  single : Wasm.Bytes
deriving DecidableEq

-- Intent, liveness and both budgets are fixed outside the submitted data.
def prepare (intent : Int) (compact : Bool) (s : String) : Except String Artifact := do
  let some raw := decode compact s | throw "invalid"
  let some pred := expect .bool (infer [.int] raw) | throw "invalid"
  unless pred.erase = .lt (.var 0) (.litInt intent) do throw "intent"
  unless (Mask.ofCut intent).isSome do throw "mask"
  let app := Expr.ite pred (.litInt 1) (.litInt 0)
  let some code := AxiomVM.compile app | throw "compile"
  unless AxiomVM.budget app = some (6, 3) do throw "budget"
  let bits := AxiomVM.encodeCode code
  let some p := Mask.fromBits bits | throw "mask"
  unless p.cut = intent ∧ bits = p.bits do throw "mask"
  let pair := emit p .pair
  let some (single, 1) := recompile pair false 2 | throw "recompile"
  unless lift single = some (p, .single) do throw "lift"
  return ⟨currentPolicy, compact, s, pair, single⟩

-- Never refresh a stale artifact by rebuilding it under the current policy.
def recheck (intent : Int) (a : Artifact) : Except String Unit := do
  unless a.policy = currentPolicy do throw "policy"
  unless (← prepare intent a.compact a.text) = a do throw "artifact"

end Predicate
