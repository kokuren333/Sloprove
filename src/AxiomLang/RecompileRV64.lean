import AxiomLang.RecompileMask

/-! # Owned RV64I threshold blocks at fresh entry

Only a0 and a1 participate. The word interpreter accepts arbitrary
sequences of three fixed-register instructions. The lifter is narrower.
-/

open Recompile.Wasm (Bytes)

namespace Recompile.RV64

abbrev Reg := BitVec 64

def word (x : Int) : Reg := BitVec.ofInt 64 x

def immediate (lo hi : UInt8) : Int :=
  let n : Int := lo.toNat / 16 + 16 * hi.toNat
  if n < 2048 then n else n - 4096

def less (x y : Reg) : Reg := if x.toInt < y.toInt then 1 else 0

/-- Little endian ADDI a1,zero,i or SLT a0,a0,a1 or SLTI a0,a0,i. -/
def step (u v lo hi : UInt8) (a t : Reg) : Option (Reg × Reg) :=
  if u = 0x93 ∧ v = 0x05 ∧ lo.toNat % 16 = 0 then some (a, word (immediate lo hi))
  else if u = 0x33 ∧ v = 0x25 ∧ lo = 0xb5 ∧ hi = 0 then some (less a t, t)
  else if u = 0x13 ∧ v = 0x25 ∧ lo.toNat % 16 = 5 then
    some (less a (word (immediate lo hi)), t)
  else none

/-- Stop exactly at the block boundary. Charge one per complete word.
Unsupported bytes or exhaustion have no successful observation. -/
def exec : Bytes → Nat → Reg → Reg → Option (Reg × Reg × Nat)
  | [], k, a, t => some (a,t,k)
  | u :: v :: lo :: hi :: bs, k+1, a, t => do
    let (a', t') ← step u v lo hi a t
    exec bs k a' t'
  | _, _, _, _ => none

inductive Form where
  | pair
  | single
deriving DecidableEq

def cost : Form → Nat
  | .pair => 2
  | .single => 1

def low (p : Mask) (base : Nat) : UInt8 := UInt8.ofNat (base + 16 * (p.cut % 16).toNat)
def high (p : Mask) : UInt8 := UInt8.ofNat ((p.cut % 4096) / 16).toNat

def emit (p : Mask) : Form → Bytes
  | .pair => [0x93,0x05,low p 0,high p,0x33,0x25,0xb5,0]
  | .single => [0x13,0x25,low p 5,high p]

/-- Only whole canonical blocks with a cutoff in the shared IR. -/
def lift (b : Bytes) : Option (Mask × Form) := do
  guard ((b.take 9).length ≤ 8)
  let lo ← b[2]?
  let hi ← b[3]?
  let p ← Mask.ofCut (immediate lo hi)
  let f := if b.length = 8 then Form.pair else Form.single
  guard (b = emit p f)
  return (p,f)

/-- Keep the reference when its scratch write is required. The caller
supplies liveness. Refuse short budgets before considering savings. -/
def recompile (b : Bytes) (live : Bool) (fuel : Nat) : Option (Bytes × Nat) := do
  let (p,f) ← lift b
  guard (cost f ≤ fuel)
  let g := if live then f else Form.single
  return (emit p g, fuel - cost f + cost g)

end Recompile.RV64
