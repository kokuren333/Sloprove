import AxiomLang.RecompileNESFusion
import AxiomProofs.RecompileNESLDAEOR
import AxiomProofs.RecompileNESWasm

open Recompile Recompile.NES Recompile.NES.LDAWasm

namespace AxiomProofs.Recompile.NES

theorem compileResetLDAEOR_iff (data : ByteArray) (pc : UInt16) (observe : Bool)
    (b : Wasm.Bytes) :
    compileResetLDAEOR data pc observe = some b ↔
      observe = false ∧ ∃ t, LDAEORSpec data t ∧ pc.toNat = t.lda.entry.pc ∧
        b = t.fusedWasm := by
  cases observe
  · cases h : liftResetLDAEOR data with
    | none => simp [compileResetLDAEOR, admitFusion, ← liftResetLDAEOR_iff, h]
    | some t =>
      by_cases ok : pc.toNat = t.lda.entry.pc <;>
        simp [compileResetLDAEOR, admitFusion, ← liftResetLDAEOR_iff, h, guard, ok,
          failure, eq_comm (a := b)]
  · simp [compileResetLDAEOR, admitFusion, guard, failure]

theorem fusion_checkpoint_refused (data : ByteArray) (pc : UInt16) (b : Wasm.Bytes) :
    compileResetLDAEOR data pc true = none ∧ checkResetLDAEOR data pc true b = false :=
  ⟨rfl,rfl⟩

/-- EOR overwrites both flags touched by LDA, even when LDA set Z or N. -/
theorem lda_flags_overwrite (p x v : UInt8) :
    ldaFlags (ldaFlags p x) v = ldaFlags p v := by
  obtain ⟨_,_,mid,c⟩ := lda_flags p x
  have kept : (ldaFlags p x).toNat % 128 / 4 = p.toNat % 128 / 4 := by omega
  generalize ldaFlags p x = q at kept c ⊢
  simp only [ldaFlags, kept, c]

-- A proof-only instantiation of the literal emitter. Its PC and file positions
-- are never used to certify a fetch or the two-instruction PC/cycle delta.
private def literal (t : LiftedLDAEOR) : LiftedLDA :=
  { t.lda with imm := t.lda.imm ^^^ t.mask }

theorem lda_eor_wasm_run (t : LiftedLDAEOR) (s r : CPU)
    (step : stepLDAEOR t s = some r) (slots : Nat) :
    run t.fusedWasm s.p slots = if 2 ≤ slots then some r.packed else none := by
  have pc : s.pc.toNat = t.lda.entry.pc := by
    apply Decidable.byContradiction
    intro bad
    rw [(stepLDAEOR_correct t s).1.mpr bad] at step
    contradiction
  obtain ⟨u,load,_⟩ := (stepLDA_correct (literal t) s).2 pc
  have h := lda_wasm_run _ _ _ load slots
  have same : u.packed = r.packed := by
    simp only [stepLDAEOR, stepLDA, literal, pc, ite_true, Option.map_some] at load step
    cases load
    cases step
    simp only [CPU.packed, stepEOR, lda_flags_overwrite]
  rw [same] at h
  exact h

theorem compileResetLDAEOR_correct (data : ByteArray) (s : CPU) (observe : Bool)
    (b : Wasm.Bytes) (h : compileResetLDAEOR data s.pc observe = some b) :
    observe = false ∧ ∃ t r, LDAEORSpec data t ∧ stepLDAEOR t s = some r ∧
      LDAEOREffect t s r ∧
      ∀ slots, run b s.p slots = if 2 ≤ slots then some r.packed else none := by
  obtain ⟨off,t,spec,pc,rfl⟩ := (compileResetLDAEOR_iff _ _ _ _).mp h
  obtain ⟨_,r,_,_,_,step,effect⟩ := (stepLDAEOR_correct t s).2 pc
  exact ⟨off,t,r,spec,step,effect,lda_eor_wasm_run t s r step⟩

theorem checkResetLDAEOR_iff (data : ByteArray) (pc : UInt16) (observe : Bool)
    (b : Wasm.Bytes) :
    checkResetLDAEOR data pc observe b = true ↔
      ∃ ref, compileResetLDAEOR data pc observe = some ref ∧
        ∀ p slots, run b p slots = run ref p slots := by
  cases h : admitFusion data pc observe with
  | none => simp [checkResetLDAEOR, compileResetLDAEOR, h]
  | some t =>
    simp only [checkResetLDAEOR, compileResetLDAEOR, h, Option.map_some,
      Option.some.injEq, exists_eq_left']
    change check (literal t) b = true ↔ ∀ p slots, run b p slots = run (literal t).wasm p slots
    constructor
    · intro ok p slots
      rw [check, decide_eq_true_eq] at ok
      simp only [run, ok, lda_decode]
    · exact fun same => (lda_check_iff _ _).mpr fun p => same p 2

theorem lda_eor_wasm_size (t : LiftedLDAEOR) :
    let v := (t.lda.imm ^^^ t.mask).toNat
    t.fusedWasm.length = (if v = 0 then 42 else if v < 32 then 43 else 44) :=
  lda_wasm_size (literal t)

theorem lda_eor_wasm_minimum (t : LiftedLDAEOR) (b : Wasm.Bytes)
    (same : ∀ p, run b p 2 = run t.fusedWasm p 2) :
    t.fusedWasm.length ≤ b.length :=
  lda_wasm_minimum (literal t) b same

end AxiomProofs.Recompile.NES
