import AxiomLang.RecompileNESReset
import AxiomLang.RecompilePrefix

/-! One immediate LDA at the mapper-zero reset entry. -/

namespace Recompile.NES

structure LiftedLDA where
  entry : Entry
  operandOffset : Nat
  imm : UInt8
  deriving DecidableEq, Repr

structure CPU where
  a : UInt8
  x : UInt8
  y : UInt8
  sp : UInt8
  p : UInt8
  pc : UInt16
  cycles : Nat
  deriving DecidableEq, Repr

/-! Specification. The status byte includes two uninterpreted bits at 4 and 5.
The pre-state is supplied after reset and before the opcode fetch. -/

def LDASpec (b : Bytes) (l : Layout) (t : LiftedLDA) : Prop :=
  ResetSpec b l t.entry ∧ t.entry.pc < 0xffff ∧
  t.operandOffset = windowOffset l (t.entry.pc + 1) ∧
  b t.entry.offset = 0xa9 ∧ b t.operandOffset = t.imm

def LDAEffect (v : UInt8) (s r : CPU) : Prop :=
  r.a = v ∧ r.x = s.x ∧ r.y = s.y ∧ r.sp = s.sp ∧
  (128 ≤ r.p.toNat ↔ 128 ≤ v.toNat) ∧ (r.p.toNat % 4 ≥ 2 ↔ v = 0) ∧
  r.p.toNat / 4 % 32 = s.p.toNat / 4 % 32 ∧ r.p.toNat % 2 = s.p.toNat % 2 ∧
  r.pc.toNat = (s.pc.toNat + 2) % 65536 ∧ r.cycles = s.cycles + 2

/-! Implementation. Translate each CPU address before accessing its byte. -/

def liftLDA (n : Nat) (b : Bytes) : Option LiftedLDA := do
  let l ← inspect n b
  let pc := (b (l.prg.stop - 4)).toNat + 256 * (b (l.prg.stop - 3)).toNat
  let i ← prgOffset l pc
  guard (b i = 0xa9)
  let j ← prgOffset l (pc + 1)
  return ⟨⟨pc, i⟩, j, b j⟩

def liftResetLDA (data : ByteArray) : Option LiftedLDA :=
  liftLDA data.size fun i => data[i]?.getD 255

/-- The shared IR describes only the new accumulator. -/
def LiftedLDA.value (t : LiftedLDA) : IntSum := .lit t.imm.toNat

def LiftedLDA.bits (t : LiftedLDA) := AxiomVM.encodeCode t.value.lower

def ldaFlags (p v : UInt8) : UInt8 :=
  let kept := p.toNat % 128 / 4 * 4 + p.toNat % 2
  UInt8.ofNat (kept + (if v = 0 then 2 else 0) + v.toNat / 128 * 128)

def stepLDA (t : LiftedLDA) (s : CPU) : Option CPU :=
  if s.pc.toNat = t.entry.pc then
    some { s with a := t.imm, p := ldaFlags s.p t.imm, pc := s.pc + 2, cycles := s.cycles + 2 }
  else none

end Recompile.NES
