import AxiomLang.RecompileNESLDA
import AxiomLang.RecompileMask

/-! A unary i32 export for one lifted mapper-zero immediate load. -/

namespace Recompile.NES

def CPU.packed (s : CPU) : Nat := 256 * s.a.toNat + s.p.toNat

namespace LDAWasm

/-- The immediate comes from the same closed accumulator expression as the VM. -/
def base (t : LiftedLDA) : Nat :=
  let a := (t.value.source.eval .nil).toNat
  256 * a + (if a = 0 then 2 else 0) + a / 128 * 128

/-- Nonnegative signed LEB128, used only for the 16-bit base. -/
def digits (n : Nat) : Wasm.Bytes :=
  if n < 64 then [UInt8.ofNat n]
  else if n < 8192 then [UInt8.ofNat (128 + n % 128), UInt8.ofNat (n / 128)]
  else [UInt8.ofNat (128 + n % 128), UInt8.ofNat (128 + n / 128 % 128),
    UInt8.ofNat (n / 16384)]

/-- local.get 0, i32.const 125, i32.and, i32.const k, i32.add, end. -/
def frame (ds : Wasm.Bytes) : Wasm.Bytes :=
  Mask.header ++ [UInt8.ofNat (ds.length + 12),1,UInt8.ofNat (ds.length + 10),0,
    32,0,65,253,0,113,65] ++ (ds ++ [106,11])

/-- Up to three digits, including legal zero padding. Reject negative terminals. -/
def readDigits : Wasm.Bytes → Option Nat
  | [a] => if a.toNat < 64 then some a.toNat else none
  | [a,b] => if 128 ≤ a.toNat ∧ b.toNat < 64 then
      some (a.toNat - 128 + 128 * b.toNat) else none
  | [a,b,c] => if 128 ≤ a.toNat ∧ 128 ≤ b.toNat ∧ c.toNat < 64 then
      some (a.toNat - 128 + 128 * (b.toNat - 128) + 16384 * c.toNat) else none
  | _ => none

/-- Check the entire fixed part, including the two length fields and exact EOF. -/
def decode (b : Wasm.Bytes) : Option Nat :=
  if (b.take 45).length ≤ 44 then
    let ds := (b.drop 39).take (b.length - 41)
    if b = frame ds then readDigits ds else none
  else none

inductive Op where
  | get
  | const (n : Nat)
  | band
  | add

/-- Free operand capacity excludes the parameter, labels and call frames.
The only constants reachable from decode fit in 20 bits. -/
def execute (p : UInt8) : List Op → Nat → List Nat → Option Nat
  | .get :: ops, free+1, st => execute p ops free (p.toNat :: st)
  | .const n :: ops, free+1, st => execute p ops free (n :: st)
  | .band :: ops, free, r :: l :: st => execute p ops (free+1) ((l &&& r) :: st)
  | .add :: ops, free, r :: l :: st => execute p ops (free+1) ((l+r) % 4294967296 :: st)
  | [], _, [x] => some x
  | _, _, _ => none

def run (b : Wasm.Bytes) (p : UInt8) (slots : Nat) : Option Nat := do
  let k ← decode b
  execute p [.get,.const 125,.band,.const k,.add] slots []

/-- Check a proposed module against a fresh lift, including its variable literal. -/
def check (t : LiftedLDA) (b : Wasm.Bytes) : Bool :=
  decide (decode b = some (base t))

end LDAWasm

def LiftedLDA.wasm (t : LiftedLDA) : Wasm.Bytes :=
  LDAWasm.frame (LDAWasm.digits (LDAWasm.base t))

/-- Use the current immutable image and post-reset PC before calling f(P). -/
def compileResetLDA (data : ByteArray) (pc : UInt16) : Option Wasm.Bytes := do
  let t ← liftResetLDA data
  guard (pc.toNat = t.entry.pc)
  return t.wasm

end Recompile.NES
