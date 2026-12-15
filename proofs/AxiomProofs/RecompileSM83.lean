import AxiomLang.RecompileSM83

/-! Correctness of the SM83 step and minimum encoded size among four flag plans. -/

open AxiomLang AxiomVM Recompile.SM83
open Recompile.Wasm (Bytes constant small)

namespace AxiomProofs.Recompile.SM83

theorem lift_iff (b : Bytes) (imm : UInt8) : lift b = some imm ↔ b = [0xc6,imm] := by
  match b with
  | [] | [_] | _ :: _ :: _ :: _ => simp [lift]
  | [op,x] => by_cases h : op = 0xc6 <;> simp [lift, h]

theorem compile_source (imm : UInt8) :
    compile (source imm) = some [.load 0, .pushInt imm.toNat, .add] ∧
    budget (source imm) = some (3,2) := ⟨rfl,rfl⟩

theorem sum_eq (a imm : UInt8) : (sum a imm).toNat = a.toNat + imm.toNat := by
  simp [sum, source, Expr.eval, Var.lookup]
  omega

theorem run_bits (a imm : UInt8) (m k : Nat) :
    runEncoded (m+2) (k+3) [.int a.toNat] (bits imm) =
      some (.inl (.ok (.int (sum a imm)))) := by
  rw [bits, runEncoded_encodeCode, AxiomVM.run]
  have h0 : 0 < m+2 := by omega
  have h1 : 1 < m+2 := by omega
  simp [exec, step, h0, h1, sum, source, Expr.eval, Var.lookup]

private theorem half_wrap (a x : UInt8) :
    (a + x) % 16 < x % 16 ↔ 16 ≤ a.toNat % 16 + x.toNat % 16 := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_mod, UInt8.toNat_mod, UInt8.toNat_add]
  change (a.toNat + x.toNat) % 256 % 16 < x.toNat % 16 ↔ _
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 256), Nat.add_mod]
  omega

private theorem carry_wrap (a x : UInt8) :
    a + x < x ↔ 256 ≤ a.toNat + x.toNat := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_add]
  have := a.toNat_lt
  have := x.toNat_lt
  omega

theorem baseline (a x : UInt8) : eval ⟨true,true⟩ a x = arithmetic a x := by
  have rz : a + x = 0 ↔ (a.toNat + x.toNat) % 256 = 0 := by
    rw [← UInt8.toNat_inj, UInt8.toNat_add]
    rfl
  have ra : a + x = UInt8.ofNat (a.toNat + x.toNat) := by
    rw [← UInt8.toNat_inj, UInt8.toNat_add]
    rfl
  simp [eval, arithmetic, sum_eq, half_wrap, carry_wrap, ← ra, rz]

theorem valid_iff (p : Plan) (x : UInt8) :
    (∀ a, eval p a x = arithmetic a x) ↔
    (x % 16 ≠ 0 → p.half = true) ∧ (x ≠ 0 → p.carry = true) := by
  constructor
  · intro valid
    have h := valid 255
    rw [← baseline] at h
    simp [eval, half_wrap, carry_wrap] at h
    constructor
    · intro hn
      have nz : x.toNat % 16 ≠ 0 := fun e => hn (UInt8.toNat_inj.mp (by
        rw [UInt8.toNat_mod]
        exact e))
      apply h.1
      omega
    · intro hn
      have nz : x.toNat ≠ 0 := fun e => hn (UInt8.toNat_inj.mp e)
      apply h.2
      omega
  · rintro ⟨hh,hc⟩ a
    rw [← baseline]
    have hhalf : (p.half && decide ((a+x)%16 < x%16)) = decide ((a+x)%16 < x%16) := by
      by_cases h : x % 16 = 0
      · simp [h]
      · simp [hh h]
    have hcarry : (p.carry && decide (a+x < x)) = decide (a+x < x) := by
      by_cases h : x = 0
      · simp [h]
      · simp [hc h]
    simp only [eval, hhalf, hcarry, Bool.true_and]

theorem choose_correct (a x : UInt8) : eval (choose x) a x = arithmetic a x := by
  apply (valid_iff _ _).mpr _ a
  simp [choose]

theorem step_iff (b : Bytes) (s t : State) :
    stepAddImm b s = some t ↔ ∃ x, b = [0xc6,x] ∧ t = spec x s := by
  have pc : s.pc + 2 = UInt16.ofNat ((s.pc.toNat + 2) % 65536) := by
    rw [← UInt16.toNat_inj, UInt16.toNat_add]
    simp
  simp [stepAddImm, Option.bind_eq_some_iff, lift_iff, choose_correct, pc, spec]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem recompile_iff (b out : Bytes) :
    recompile b = some out ↔ ∃ x, b = [0xc6,x] ∧ out = emit (choose x) x := by
  simp [recompile, Option.map_eq_some_iff, lift_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem emit_size (p : Plan) (x : UInt8) :
    (emit p x).length = 54 + (if x.toNat < 64 then 0 else 1) +
      (if p.half then 12 else 0) +
      (if p.carry then (if x.toNat < 64 then 9 else 10) else 0) := by
  have digit : small x.toNat = true ↔ x.toNat < 64 := by
    simp [small]
    omega
  have header : Recompile.Mask.header.length = 28 := rfl
  simp only [emit, body, constant, List.length_append, header, digit]
  split <;> split <;> split <;> rfl

/-- The cost is measured on emitted bytes. Feasibility is defined on the
arithmetic plans. The external Wasm execution check is separate. -/
theorem minimum (x : UInt8) (p : Plan) (ok : ∀ a, eval p a x = arithmetic a x) :
    (emit (choose x) x).length ≤ (emit p x).length := by
  obtain ⟨hh,hc⟩ := (valid_iff p x).mp ok
  rw [emit_size, emit_size]
  have hm : (choose x).half = true → p.half = true := by simpa [choose] using hh
  have cm : (choose x).carry = true → p.carry = true := by simpa [choose] using hc
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) ?_) ?_
  · split
    · next h => simp [hm h]
    · exact Nat.zero_le _
  · split
    · next h => simp [cm h]
    · exact Nat.zero_le _

end AxiomProofs.Recompile.SM83
