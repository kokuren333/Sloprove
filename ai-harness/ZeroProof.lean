import ZeroRows
import AxiomProofs.RecompileWasmZero

namespace ZeroReplay
open Recompile.Wasm.Zero

/-- Descriptor specification. Empty writes have different overlap and host rules. -/
def Eligible (r : Row) : Prop :=
  r.a + r.b ≤ 16 ∧ r.c + r.d ≤ 16 ∧
  (r.a + r.b ≤ r.c ∨ r.c + r.d ≤ r.a) ∧
  r.zero = true ∧ r.fresh = true ∧ r.clean = true ∧ r.indexed = false

theorem allowed_iff (r : Row) (prior : r.b ≠ 0) (last : r.d ≠ 0) :
    r.allowed = true ↔ Eligible r := by
  simp [Row.allowed, check, Row.facts, required, Row.host, Row.prior, Row.last,
    Segment.stop, prior, last, Eligible]
  constructor
  · rintro ⟨⟨⟨⟨⟨fresh, index⟩, endB⟩, endA, apart⟩, zero⟩, host⟩
    exact ⟨endA, endB, apart, zero, fresh, host 0 (Nat.pos_of_ne_zero last), index⟩
  · rintro ⟨endA, endB, apart, zero, fresh, host, index⟩
    exact ⟨⟨⟨⟨⟨fresh, index⟩, endB⟩, endA, apart⟩, zero⟩, fun _ _ => host⟩

/-- Even an arbitrary proposal must pass the checker before it can be accepted. -/
theorem accept_sound (r : Row) (proposal : Bool) (ok : r.accept proposal = true) :
    r.facts = required ∧
    initMemory 16 (r.prior ++ [r.last]) r.host = initMemory 16 r.prior r.host := by
  have checked := (Bool.and_eq_true _ _).mp ok
  have sound := AxiomProofs.Recompile.Wasm.Zero.check_sound [] checked.2
  simpa only [Option.some.injEq, List.append_nil] using sound

example : (Row.mk 0 4 4 12 true true true false).accept true = true := by decide +kernel
example : (Row.mk 0 4 4 12 true true false false).accept true = false := by decide +kernel

#print axioms allowed_iff
#print axioms accept_sound
end ZeroReplay
