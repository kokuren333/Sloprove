import AxiomLang.RecompileMask

/-! # Exact lifting and branch elimination for signed threshold masks -/

open AxiomLang AxiomVM Recompile Recompile.Mask
open Recompile.Wasm (Bytes sign7 digit)

namespace AxiomProofs.Recompile.Mask

theorem compile_source (p : Mask) :
    compile p.source = some p.code ∧ budget p.source = some (6,3) := by
  exact ⟨rfl, rfl⟩

theorem value_eq (p : Mask) (x : Int) :
    p.value x = if x < p.cut then 1 else 0 := by
  by_cases h : x < p.cut <;> simp [value, source, Expr.eval, Var.lookup, h]

theorem exec_code (p : Mask) (x : Int) (m k : Nat) :
    exec (m + 3) [.int x] (k + 6) p.code [] = .cont [.int (p.value x)] k := by
  rw [value_eq]
  have h0 : 0 < m + 3 := by omega
  have h1 : 1 < m + 3 := by omega
  have h2 : 2 < m + 3 := by omega
  by_cases h : x < p.cut <;> simp [code, exec, step, h0, h1, h2, h]

theorem run_bits (p : Mask) (x : Int) (m k : Nat) :
    runEncoded (m + 3) (k + 6) [.int x] p.bits = some (.inl (.ok (.int (p.value x)))) := by
  rw [bits, runEncoded_encodeCode, AxiomVM.run, exec_code]

theorem bits_length (p : Mask) : p.bits.length = 32 + p.cut.natAbs := by
  have aux (i : Int) : (encodeInstr (.pushInt i)).length = i.natAbs + 6 := by
    cases i <;> simp [encodeInstr, encodeInt, encodeNat_length]
  simp only [bits, code, encodeCode, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil, aux]
  change 5 + (_ + (4 + (7 + (6 + (4 + 0))))) = _
  omega

private theorem cut_bounds (p : Mask) : -64 ≤ p.cut ∧ p.cut < 64 :=
  of_decide_eq_true p.fits

private theorem cut_back (p : Mask) : ofCut p.cut = some p := by
  simp [ofCut, p.fits]

theorem fromBits_bits (p : Mask) : fromBits p.bits = some p := by
  have bound : p.bits.length ≤ 96 := by
    rw [bits_length]
    have := cut_bounds p
    omega
  have dec : decodeCode p.bits = some p.code := decodeCode_encodeCode _
  have idx : p.code[1]? = some (.pushInt p.cut) := rfl
  simp [fromBits, guard, Nat.min_eq_right (show p.bits.length ≤ 97 by omega),
    bound, dec, idx, cut_back]

theorem bits_fromBits {bs : List Bool} {p : Mask} (h : fromBits bs = some p) :
    bs = p.bits := by
  simp [fromBits, guard] at h
  split at h
  · rw [Option.bind_some] at h
    obtain ⟨ops, hd, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨op, _, ho⟩ := Option.bind_eq_some_iff.mp hr
    split at ho
    · obtain ⟨q, _, hq⟩ := Option.bind_eq_some_iff.mp ho
      split at hq
      · cases hq
        subst ops
        exact (encodeCode_decodeCode hd).symm
      · contradiction
    · contradiction
  · contradiction

theorem emit_size (p : Mask) (f : Form) :
    (p.emit f).length = if f = .direct then 38 else 46 := by
  cases f <;> rfl

private theorem signed (p : Mask) : sign7 (digit p.cut) = p.cut := by
  have ht : (digit p.cut).toNat = (p.cut % 128).toNat :=
    Nat.mod_eq_of_lt (by omega)
  have := cut_bounds p
  unfold sign7
  rw [ht]
  split <;> omega

theorem lift_emit (p : Mask) (f : Form) : lift (p.emit f) = some (p,f) := by
  have idx : (p.emit f)[35]? = some (digit p.cut) := by cases f <;> rfl
  have tag : (p.emit f)[37]? = some (if f = .direct then 11 else 4) := by cases f <;> rfl
  have bound : (p.emit f).length ≤ 46 := by rw [emit_size]; split <;> decide
  simp [lift, guard, Nat.min_eq_right (show (p.emit f).length ≤ 47 by omega),
    bound, idx, signed, cut_back, tag]
  cases f <;> simp

theorem emit_lift {b : Bytes} {p : Mask} {f : Form} (h : lift b = some (p,f)) :
    b = p.emit f := by
  simp [lift, guard] at h
  split at h
  · rw [Option.bind_some] at h
    obtain ⟨d, _, hd⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, _, hq⟩ := Option.bind_eq_some_iff.mp hd
    generalize (if b[37]? = some 11 then Form.direct else Form.branch) = g at hq
    split at hq
    · cases hq
      assumption
    · contradiction
  · contradiction

private theorem execute_emit (p : Mask) (f : Form) (x : Int) :
    execute x ((p.emit f).drop 32) = some (p.value x) := by
  have tail : (p.emit f).drop 32 = p.ops f ++ [11] := by cases f <;> rfl
  rw [tail, value_eq]
  cases f <;> by_cases h : x < p.cut <;> simp [ops, execute, signed, h] <;> rfl

theorem run_emit (p : Mask) (f : Form) (x : Int) :
    Mask.run (p.emit f) x =
      if -2147483648 ≤ x ∧ x < 2147483648 then some (p.value x) else none := by
  unfold Mask.run guard
  split <;> simp [lift_emit, execute_emit]

/-- Universal preservation includes out-of-domain refusals. The VM view
is for a fresh entry with its own unchanged budget and typed slot. -/
theorem recompile_sound {b out : Bytes} (h : recompile b = some out) :
    ∃ p : Mask, ∃ f : Form, b = p.emit f ∧ out = p.emit .direct ∧
      out.length = 38 ∧ out.length ≤ b.length ∧
      (∀ x, Mask.run out x = Mask.run b x) ∧
      (∀ x : Int, -2147483648 ≤ x → x < 2147483648 → ∀ m k : Nat,
        Mask.run out x = some (p.value x) ∧
        runEncoded (m + 3) (k + 6) [.int x] p.bits = some (.inl (.ok (.int (p.value x))))) := by
  obtain ⟨⟨p,f⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [emit_lift hl]
  refine ⟨p, f, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [emit_size, emit_size]; cases f <;> decide
  · intro x
    rw [run_emit, run_emit]
  · intro x lo hi m k
    exact ⟨by rw [run_emit, ite_eq_left ⟨lo, hi⟩], run_bits p x m k⟩

theorem recompile_emit (p : Mask) (f : Form) :
    recompile (p.emit f) = some (p.emit .direct) := by
  simp [recompile, lift_emit]

/-- Two different thresholds disagree at the smaller threshold, even
when samples far from the boundary all agree. -/
theorem distinguish {p q : Mask} (ne : p ≠ q) (f g : Form) :
    let x := min p.cut q.cut
    Mask.run (p.emit f) x ≠ Mask.run (q.emit g) x := by
  have hp := cut_bounds p
  have hq := cut_bounds q
  have diff : p.cut ≠ q.cut := by
    intro e
    apply ne
    cases p; cases q
    simp_all
  have range : -2147483648 ≤ min p.cut q.cut ∧ min p.cut q.cut < 2147483648 := by omega
  dsimp only
  rw [run_emit, run_emit, ite_eq_left range, ite_eq_left range, value_eq, value_eq]
  split <;> split <;> simp <;> omega

/-- Minimality only over the two admitted module forms at all cutoffs. -/
theorem minimum (p : Mask) {b : Bytes}
    (same : ∀ x, Mask.run b x = Mask.run (p.emit .branch) x) :
    (p.emit .direct).length ≤ b.length ∧
      (b.length = (p.emit .direct).length ↔ b = p.emit .direct) := by
  cases h : lift b with
  | none =>
    have hx := same 0
    rw [run_emit, ite_eq_left (by decide)] at hx
    simp [Mask.run, guard, h] at hx
  | some pf =>
    obtain ⟨q,f⟩ := pf
    rw [emit_lift h] at same ⊢
    have eq : q = p := by
      apply Decidable.byContradiction
      intro ne
      exact distinguish ne f .branch (same _)
    subst q
    cases f
    · have ne : p.emit .branch ≠ p.emit .direct := by
        intro e
        have := congrArg List.length e
        rw [emit_size, emit_size] at this
        contradiction
      simp [emit_size, ne]
    · simp

theorem check_artifacts (p q : Mask) (f : Form) :
    check p.bits (q.emit f) =
      some (if p = q then .equivalent else .different (min p.cut q.cut)) := by
  simp [check, fromBits_bits, lift_emit]

theorem check_none_iff (bs : List Bool) (b : Bytes) :
    check bs b = none ↔ fromBits bs = none ∨ lift b = none := by
  cases hb : fromBits bs <;> cases hw : lift b <;> simp [check, hb, hw]

/-- Only the fresh typed invocation is compared. Budgets stay on the VM
side. Unsupported inputs supply neither a certificate nor a witness. -/
theorem check_sound {bs : List Bool} {b : Bytes} {v : Verdict} :
    check bs b = some v →
    let agrees := fun (x : Int) (m k : Nat) =>
      (Mask.run b x).map (fun y => Sum.inl (Except.ok (Value.int y))) =
        runEncoded (m + 3) (k + 6) [.int x] bs
    match v with
    | .equivalent => ∀ x, -2147483648 ≤ x → x < 2147483648 → ∀ m k, agrees x m k
    | .different x => -2147483648 ≤ x ∧ x < 2147483648 ∧ ∀ m k, ¬agrees x m k := by
  intro h
  unfold check at h
  obtain ⟨p, hp, h'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨q,f⟩, hq, hv⟩ := Option.bind_eq_some_iff.mp h'
  rw [bits_fromBits hp, emit_lift hq]
  by_cases eq : p = q
  · subst q
    simp at hv
    subst v
    dsimp only
    intro x lo hi m k
    simp [run_emit, run_bits, lo, hi]
  · simp [eq] at hv
    subst v
    have := cut_bounds p
    have hqBounds := cut_bounds q
    have range : -2147483648 ≤ min p.cut q.cut ∧ min p.cut q.cut < 2147483648 := by omega
    refine ⟨range.1, range.2, ?_⟩
    intro m k
    have ne := distinguish eq .direct f
    simp only [run_emit, ite_eq_left range, ne_eq, Option.some.injEq] at ne
    simp [run_emit, range, run_bits, Ne.symm ne]

end AxiomProofs.Recompile.Mask
