import AxiomLang.RecompileNESLDAEOR
import AxiomLang.RecompileNESWasm

namespace Recompile.NES

/-- The host must exclude other intermediate observations such as interrupts.
A requested LDA checkpoint always prevents final-only emission. -/
def admitFusion (data : ByteArray) (pc : UInt16) (observeLDA : Bool) :
    Option LiftedLDAEOR := do
  guard (observeLDA = false)
  let t ← liftResetLDAEOR data
  guard (pc.toNat = t.lda.entry.pc)
  return t

/-- Evaluate the same closed expression as the VM. Only P & 125 is dynamic. -/
def LiftedLDAEOR.fusedBase (t : LiftedLDAEOR) : Nat :=
  let a := (t.value.source.eval .nil).toNat
  256 * a + (if a = 0 then 2 else 0) + a / 128 * 128

def LiftedLDAEOR.fusedWasm (t : LiftedLDAEOR) : Wasm.Bytes :=
  LDAWasm.frame (LDAWasm.digits t.fusedBase)

def compileResetLDAEOR (data : ByteArray) (pc : UInt16) (observeLDA : Bool) :
    Option Wasm.Bytes :=
  (admitFusion data pc observeLDA).map LiftedLDAEOR.fusedWasm

/-- Recheck the source contract and decode the entire candidate, allowing padding. -/
def checkResetLDAEOR (data : ByteArray) (pc : UInt16) (observeLDA : Bool)
    (b : Wasm.Bytes) : Bool :=
  match admitFusion data pc observeLDA with
  | none => false
  | some t => decide (LDAWasm.decode b = some t.fusedBase)

end Recompile.NES
