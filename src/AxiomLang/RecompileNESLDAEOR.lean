import AxiomLang.RecompileNESLDA

namespace Recompile.NES

/-- Absolute file positions for both instructions. -/
structure LiftedLDAEOR where
  lda : LiftedLDA
  opcodeOffset : Nat
  operandOffset : Nat
  mask : UInt8
  deriving DecidableEq, Repr

/-! Specification. The reset entry fixes the first absolute offset.
All four reads must map into PRG, even at a mirror. -/

def LDAEORSpec (data : ByteArray) (t : LiftedLDAEOR) : Prop :=
  ∃ l, inspectBytes data = some l ∧ resetEntry data = some t.lda.entry ∧
    t.lda.entry.pc + 3 < 65536 ∧
    t.lda.operandOffset = windowOffset l (t.lda.entry.pc + 1) ∧
    t.opcodeOffset = windowOffset l (t.lda.entry.pc + 2) ∧
    t.operandOffset = windowOffset l (t.lda.entry.pc + 3) ∧
    data[t.lda.entry.offset]? = some 0xa9 ∧ data[t.lda.operandOffset]? = some t.lda.imm ∧
    data[t.opcodeOffset]? = some 0x49 ∧ data[t.operandOffset]? = some t.mask ∧
    16 ≤ t.lda.entry.offset ∧ t.lda.entry.offset < l.prg.stop ∧
    16 ≤ t.lda.operandOffset ∧ t.lda.operandOffset < l.prg.stop ∧
    16 ≤ t.opcodeOffset ∧ t.opcodeOffset < l.prg.stop ∧
    16 ≤ t.operandOffset ∧ t.operandOffset < l.prg.stop ∧ l.prg.stop ≤ data.size

def LDAEOREffect (t : LiftedLDAEOR) (s r : CPU) : Prop :=
  r.a = t.lda.imm ^^^ t.mask ∧ r.x = s.x ∧ r.y = s.y ∧ r.sp = s.sp ∧
  (128 ≤ r.p.toNat ↔ 128 ≤ r.a.toNat) ∧ (r.p.toNat % 4 ≥ 2 ↔ r.a = 0) ∧
  r.p.toNat / 4 % 32 = s.p.toNat / 4 % 32 ∧ r.p.toNat % 2 = s.p.toNat % 2 ∧
  r.pc.toNat = (s.pc.toNat + 4) % 65536 ∧ r.cycles = s.cycles + 4

/-! Implementation. Refuse the entire block on a failed successor fetch. -/

def liftResetLDAEOR (data : ByteArray) : Option LiftedLDAEOR := do
  let lda ← liftResetLDA data
  let l ← inspectBytes data
  let i ← prgOffset l (lda.entry.pc + 2)
  guard (data[i]? = some 0x49)
  let j ← prgOffset l (lda.entry.pc + 3)
  let mask ← data[j]?
  return ⟨lda,i,j,mask⟩

def stepEOR (mask : UInt8) (s : CPU) : CPU :=
  let v := s.a ^^^ mask
  { s with a := v, p := ldaFlags s.p v, pc := s.pc + 2, cycles := s.cycles + 2 }

def stepLDAEOR (t : LiftedLDAEOR) (s : CPU) : Option CPU :=
  (stepLDA t.lda s).map (stepEOR t.mask)

/-- Constant propagation for the final accumulator projection only. -/
def LiftedLDAEOR.value (t : LiftedLDAEOR) : IntSum :=
  .lit (t.lda.imm ^^^ t.mask).toNat

def LiftedLDAEOR.bits (t : LiftedLDAEOR) := AxiomVM.encodeCode t.value.lower

end Recompile.NES
