import AxiomLang.RecompileNESWasm
import AxiomProofs.RecompileNESLDA

open Recompile Recompile.NES Recompile.NES.LDAWasm

namespace AxiomProofs.Recompile.NES

theorem lda_read_digits (n : Nat) (h : n < 65536) :
    readDigits (digits n) = some n := by
  unfold digits
  repeat' split
  all_goals simp only [readDigits, UInt8.toNat_ofNat', Nat.reducePow] <;>
    split <;> first | (apply congrArg some; omega) | omega

private theorem frame_length (ds : Wasm.Bytes) : (frame ds).length = 41 + ds.length := by
  have h : Mask.header.length = 28 := rfl
  simp only [frame, List.length_append, h, List.length_cons, List.length_nil]
  omega

private theorem base_eq (t : LiftedLDA) :
    base t = 256 * t.imm.toNat + (if t.imm.toNat = 0 then 2 else 0) +
      t.imm.toNat / 128 * 128 := by
  rfl

private theorem base_lt (t : LiftedLDA) : base t < 65536 := by
  rw [base_eq]
  have := t.imm.toNat_lt
  split <;> omega

theorem lda_wasm_size (t : LiftedLDA) :
    t.wasm.length = (if t.imm.toNat = 0 then 42 else if t.imm.toNat < 32 then 43 else 44) := by
  rw [LiftedLDA.wasm, frame_length, digits, base_eq]
  repeat' split
  all_goals first | rfl | omega

theorem lda_decode (t : LiftedLDA) : decode t.wasm = some (base t) := by
  have h : t.wasm.length ≤ 44 := by rw [lda_wasm_size]; split <;> first | decide | (split <;> decide)
  have tail (ds : Wasm.Bytes) : (frame ds).drop 39 = ds ++ [106,11] := rfl
  rw [decode, List.length_take, Nat.min_eq_right (show t.wasm.length ≤ 45 by omega),
    ite_eq_left h]
  simp only [ite_true, LiftedLDA.wasm, tail, frame_length, Nat.add_sub_cancel_left,
    List.take_left, lda_read_digits _ (base_lt t)]

private theorem mask_eq (p : UInt8) :
    p.toNat &&& 125 = p.toNat % 128 / 4 * 4 + p.toNat % 2 := by
  have lo : (p.toNat &&& 125) % 4 = p.toNat % 2 := by
    rw [show 4 = 2^2 by rfl, Nat.and_mod_two_pow]
    change p.toNat % 4 &&& 1 = _
    rw [Nat.and_one_is_mod]
    omega
  have hi : (p.toNat &&& 125) / 4 = p.toNat / 4 % 32 := by
    rw [show 4 = 2^2 by rfl, Nat.and_div_two_pow]
    exact Nat.and_two_pow_sub_one_eq_mod (p.toNat / 4) 5
  omega

private theorem packed_eq (t : LiftedLDA) (p : UInt8) :
    (p.toNat &&& 125) + base t = 256 * t.imm.toNat + (ldaFlags p t.imm).toNat := by
  rw [mask_eq, base_eq]
  have := t.imm.toNat_lt
  have hz : t.imm.toNat = 0 ↔ t.imm = 0 := UInt8.toNat_inj (a := t.imm) (b := 0)
  simp only [ldaFlags, UInt8.toNat_ofNat', Nat.reducePow, hz]
  split <;> omega

theorem lda_wasm_run (t : LiftedLDA) (s r : CPU) (step : stepLDA t s = some r)
    (slots : Nat) :
    run t.wasm s.p slots = if 2 ≤ slots then some r.packed else none := by
  simp only [run, lda_decode, Option.bind_eq_bind, Option.bind_some]
  match slots with
  | 0 | 1 => rfl
  | n+2 =>
    change some (((s.p.toNat &&& 125) + base t) % 4294967296) = _
    rw [ite_eq_left (by omega), Nat.mod_eq_of_lt (by
      have := base_lt t
      have : (s.p.toNat &&& 125) ≤ 125 := Nat.and_le_right
      omega), packed_eq]
    unfold stepLDA at step
    split at step
    · cases step
      rfl
    contradiction

theorem compileResetLDA_iff (data : ByteArray) (s : CPU) (b : Wasm.Bytes) :
    compileResetLDA data s.pc = some b ↔
      ∃ t r, liftResetLDA data = some t ∧ stepLDA t s = some r ∧ b = t.wasm := by
  cases h : liftResetLDA data with
  | none => simp [compileResetLDA,h]
  | some t =>
    by_cases pc : s.pc.toNat = t.entry.pc <;>
      simp [compileResetLDA,h,stepLDA,guard,pc,failure] <;> grind

theorem compileResetLDA_correct (data : ByteArray) (s : CPU) (b : Wasm.Bytes)
    (h : compileResetLDA data s.pc = some b) :
    ∃ t r, liftResetLDA data = some t ∧ stepLDA t s = some r ∧ LDAEffect t.imm s r ∧
      ∀ slots, run b s.p slots = if 2 ≤ slots then some r.packed else none := by
  obtain ⟨t,r,lift,step,rfl⟩ := (compileResetLDA_iff data s b).mp h
  obtain ⟨refuse,ok⟩ := stepLDA_correct t s
  obtain ⟨u,eq,effect⟩ := ok (by grind)
  cases Option.some.inj (eq.symm.trans step)
  exact ⟨t,_,lift,step,effect,lda_wasm_run t s _ step⟩

private theorem digits_bound {ds : Wasm.Bytes} {k : Nat} (h : readDigits ds = some k) :
    k < 1048576 ∧ (digits k).length ≤ ds.length := by
  unfold readDigits at h
  split at h
  · split at h <;> cases h
    simp [digits, *]
    omega
  · rename_i a b
    have := a.toNat_lt
    split at h <;> cases h
    unfold digits
    repeat' split
    all_goals simp only [List.length_cons, List.length_nil]; omega
  · rename_i a b c
    have := a.toNat_lt
    have := b.toNat_lt
    split at h <;> cases h
    unfold digits
    repeat' split
    all_goals simp only [List.length_cons, List.length_nil]; omega
  · contradiction

theorem lda_decode_bound {b : Wasm.Bytes} {k : Nat} (h : decode b = some k) :
    k < 1048576 ∧ 41 + (digits k).length ≤ b.length ∧ b.length ≤ 44 := by
  unfold decode at h
  split at h
  · rename_i cap
    rw [List.length_take] at cap
    dsimp only at h
    split at h
    · rename_i eq
      obtain ⟨small,le⟩ := digits_bound h
      refine ⟨small,?_,by omega⟩
      rw [eq, frame_length]
      exact Nat.add_le_add_left le _
    · contradiction
  · contradiction

/-- At P = 0 the full addend is observable without wrap. This characterizes
equivalence only inside the restricted decoder and operand model. -/
theorem lda_check_iff (t : LiftedLDA) (b : Wasm.Bytes) :
    check t b = true ↔ ∀ p, run b p 2 = run t.wasm p 2 := by
  rw [check, decide_eq_true_eq]
  constructor
  · intro h p
    simp only [run, h, lda_decode]
  intro same
  specialize same 0
  simp only [run, lda_decode, Option.bind_eq_bind, Option.bind_some] at same
  cases h : decode b with
  | none => rw [h] at same; contradiction
  | some k =>
    rw [h] at same
    change some ((0 + k) % 4294967296) = some ((0 + base t) % 4294967296) at same
    have := (lda_decode_bound h).1
    have := base_lt t
    have val := Option.some.inj same
    exact congrArg some (by omega)

theorem lda_wasm_minimum (t : LiftedLDA) (b : Wasm.Bytes)
    (same : ∀ p, run b p 2 = run t.wasm p 2) : t.wasm.length ≤ b.length := by
  have h := (lda_check_iff t b).mpr same
  rw [check, decide_eq_true_eq] at h
  rw [LiftedLDA.wasm, frame_length]
  exact (lda_decode_bound h).2.1

end AxiomProofs.Recompile.NES
