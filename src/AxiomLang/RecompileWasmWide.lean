import AxiomLang.RecompileWasm

/-! # Close the bounded Wasm sum exit under folding

Keep the original grammar for sums. Also admit a complete module containing
just one canonical three-byte signed immediate, so outputs can be lifted again.
-/

namespace Recompile.Wasm.Wide

def narrow (x : Int) : Prop := -8192 ≤ x ∧ x < 8192
instance (x : Int) : Decidable (narrow x) := inferInstanceAs (Decidable (_ ∧ _))

def cont (x : Int) : UInt8 := UInt8.ofNat ((x % 128).toNat + 128)

def triple (x : Int) : Bytes :=
  frame [65, cont x, cont (x / 128), digit (x / 16384)]

def encode (x : Int) : Option Bytes :=
  if narrow x then emit (.lit x)
  else if -1048576 ≤ x ∧ x < 1048576 then some (triple x)
  else none

/-- Match exactly five bytes after the fixed prefix. Check the entire frame
including the continuation bits, shortest spelling and both lengths. -/
def readWide (b : Bytes) : Option Int :=
  match b.drop 31 with
  | [65, a, m, z, 11] =>
    let x := (a.toNat : Int) - 128 + 128 * ((m.toNat : Int) - 128) + 16384 * sign7 z
    if ¬narrow x ∧ encode x = some b then some x else none
  | _ => none

def lift (b : Bytes) : Option IntSum :=
  (Wasm.lift b).orElse fun _ => (readWide b).map IntSum.lit

def run (b : Bytes) : Option Int :=
  (Wasm.run b).orElse fun _ => readWide b

/-- Check source resources before emitting even a shorter equivalent result.
No unary VM serialization is needed to run this admission procedure. -/
def recompile (c : Contract) (fuel : Nat) (b : Bytes) : Option (Bytes × Nat) := do
  guard (c.allowReplacement && !c.observeSteps)
  let t ← lift b
  let (v, k) ← replay c fuel t.lower []
  let out ← encode v
  return (out, k + 1)

end Recompile.Wasm.Wide
