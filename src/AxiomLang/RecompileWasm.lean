import AxiomLang.RecompileAdmission

/-! # A bounded WebAssembly exit for closed IntSum programs

One exported function f : () → i32. No imports, locals or memory.
Use minimal one- or two-byte signed immediates and one-byte lengths.
-/

namespace Recompile.Wasm

abbrev Bytes := List UInt8

def small (x : Int) : Bool := decide (-64 ≤ x ∧ x < 64)

def digit (x : Int) : UInt8 := UInt8.ofNat (x % 128).toNat

def constant (x : Int) : Bytes :=
  if small x then [65, digit x]
  else [65, UInt8.ofNat ((x % 128).toNat + 128), digit (x / 128)]

def body : IntSum → Bytes
  | .lit x => constant x
  | .add l r => body l ++ body r ++ [106]

def fits : IntSum → Bool
  | .lit x => decide (-8192 ≤ x ∧ x < 8192)
  | .add l r =>
    let x := l.source.eval .nil + r.source.eval .nil
    fits l && fits r && decide (-2147483648 ≤ x ∧ x < 2147483648)

def header : Bytes :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 127, 3, 2, 1, 0,
   7, 5, 1, 1, 102, 0, 0, 10]

def frame (ops : Bytes) : Bytes :=
  header ++ [UInt8.ofNat (ops.length + 4), 1, UInt8.ofNat (ops.length + 2), 0] ++
    (ops ++ [11])

def emit (t : IntSum) : Option Bytes :=
  if fits t && (body t).length ≤ 123 then some (frame (body t)) else none

def sign7 (b : UInt8) : Int :=
  if b.toNat < 64 then b.toNat else (b.toNat : Int) - 128

/-- Postfix reader. Instantiate it once with tree constructors and once
with signed i32 operations. The final end byte must exhaust the input. -/
def readBody {α : Type} (push : Int → α) (plus : α → α → α) :
    Bytes → List α → Option α
  | 65 :: b :: rest, s =>
    if b.toNat < 128 then readBody push plus rest (push (sign7 b) :: s)
    else match rest with
      | hi :: tail =>
        if hi.toNat < 128 then
          readBody push plus tail (push ((b.toNat : Int) - 128 + 128 * sign7 hi) :: s)
        else none
      | [] => none
  | 106 :: rest, r :: l :: s => readBody push plus rest (plus l r :: s)
  | [11], [x] => some x
  | _, _ => none

/-- The length cap bounds parsing. Exact reserialization checks all header
fields, lengths, local declarations and canonical signed encodings. -/
def lift (bytes : Bytes) : Option IntSum := do
  guard ((bytes.take 156).length ≤ 155)
  let t ← readBody IntSum.lit IntSum.add (bytes.drop 31) []
  guard (emit t = some bytes)
  return t

def add32 (l r : Int) : Int :=
  (l + r + 2147483648) % 4294967296 - 2147483648

def run (bytes : Bytes) : Option Int :=
  (lift bytes).bind fun _ => readBody id add32 (bytes.drop 31) []

/-- Refuse if the source fails the hosted contract, even when its final
value fits. The returned fuel belongs to the VM view of the output. -/
def recompile (c : Contract) (fuel : Nat) (bytes : Bytes) : Option (Bytes × Nat) := do
  guard (c.allowReplacement && !c.observeSteps)
  let t ← lift bytes
  let (v, k) ← replay c fuel t.lower []
  let out ← emit (.lit v)
  return (out, k + 1)

end Recompile.Wasm
