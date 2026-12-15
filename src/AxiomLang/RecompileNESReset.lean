import AxiomLang.RecompileNES

namespace Recompile.NES

structure Entry where
  pc : Nat
  offset : Nat
  deriving DecidableEq, Repr

/-! Specification. Two 16 KiB CPU windows. The upper window starts at
bank one only when the file has two banks. -/

def windowOffset (l : Layout) (a : Nat) : Nat :=
  if a < 0xc000 then 16 + (a - 0x8000)
  else (if l.prg.length = 16384 then 16 else 16400) + (a - 0xc000)

def ResetSpec (b : Bytes) (l : Layout) (e : Entry) : Prop :=
  e.pc = (b (l.prg.stop - 4)).toNat + 256 * (b (l.prg.stop - 3)).toNat ∧
  0x8000 ≤ e.pc ∧ e.pc < 0x10000 ∧ e.offset = windowOffset l e.pc

/-! Implementation. Only the PRG geometry is checked by the address helper.
Use resetEntry for untrusted bytes. -/

def prgOffset (l : Layout) (a : Nat) : Option Nat :=
  if l.prg.offset = 16 ∧ (l.prg.length = 16384 ∨ l.prg.length = 32768) ∧
      0x8000 ≤ a ∧ a < 0x10000 then
    some (l.prg.offset + (a - 0x8000) % l.prg.length)
  else none

def reset (n : Nat) (b : Bytes) : Option Entry := do
  let l ← inspect n b
  let lo ← prgOffset l 0xfffc
  let hi ← prgOffset l 0xfffd
  let pc := (b lo).toNat + 256 * (b hi).toNat
  let offset ← prgOffset l pc
  return ⟨pc, offset⟩

def resetEntry (data : ByteArray) : Option Entry :=
  reset data.size fun i => data[i]?.getD 255

end Recompile.NES
