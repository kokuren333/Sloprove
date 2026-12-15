/-! Strict mapper-zero iNES layout. Only physical file ranges are observed. -/

namespace Recompile.NES

structure Segment where
  offset : Nat
  length : Nat
  deriving DecidableEq, Repr

def Segment.stop (s : Segment) := s.offset + s.length

structure Layout where
  prg : Segment
  chr : Segment
  deriving DecidableEq, Repr

/-! Specification. The file size is independent of the declared bank counts.
The byte function is only observed below that size. -/

abbrev Bytes := Nat → UInt8

def Supported (p c n : Nat) : Prop :=
  (p = 1 ∨ p = 2) ∧ (c = 0 ∨ c = 1) ∧ n = 16 + 16384 * p + 8192 * c

def Exact (p c n : Nat) (l : Layout) : Prop :=
  l.prg.offset = 16 ∧ l.prg.length = 16384 * p ∧
  l.chr.offset = l.prg.stop ∧ l.chr.length = 8192 * c ∧ l.chr.stop = n

/-- Byte 6 may declare mirroring and battery. Byte 7 and all extensions
must be clear. Counts and length are checked separately. -/
def HeaderOK (b : Bytes) : Prop :=
  b 0 = 0x4e ∧ b 1 = 0x45 ∧ b 2 = 0x53 ∧ b 3 = 0x1a ∧
  (b 6).toNat < 4 ∧ ∀ i, 7 ≤ i → i < 16 → b i = 0

/-! Implementation. Use the arithmetic entry only after validating the header. -/

def admitLayout (prg chr fileBytes : Nat) : Option Layout :=
  if 1 ≤ prg ∧ prg ≤ 2 ∧ chr ≤ 1 then
    let code : Segment := ⟨16, 16384 * prg⟩
    let tiles : Segment := ⟨code.stop, 8192 * chr⟩
    if tiles.stop = fileBytes then some ⟨code, tiles⟩ else none
  else none

def inspect (n : Nat) (b : Bytes) : Option Layout :=
  if n < 16 then none
  else if b 0 = 0x4e ∧ b 1 = 0x45 ∧ b 2 = 0x53 ∧ b 3 = 0x1a ∧
      (b 6).toNat < 4 ∧ (List.range 9).all (fun j => b (7 + j) == 0) then
    admitLayout (b 4).toNat (b 5).toNat n
  else none

def inspectBytes (data : ByteArray) : Option Layout :=
  inspect data.size fun i => data[i]?.getD 255

end Recompile.NES
