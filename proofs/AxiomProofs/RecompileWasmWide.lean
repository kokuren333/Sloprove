import AxiomLang.RecompileWasmWide
import AxiomProofs.RecompileWasm

/-! # Signed immediate closure, optimality and resource preservation -/

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide

namespace AxiomProofs.Recompile.Wasm.Wide

private theorem density (t : IntSum) (ok : fits t = true) :
    (t.source.eval .nil : Int).natAbs ≤ 2048 * ((body t).length + 1) := by
  induction t with
  | lit x =>
    simp only [fits, decide_eq_true_eq] at ok
    change x.natAbs ≤ 2048 * ((constant x).length + 1)
    unfold constant
    split
    · rename_i h
      simp only [small, decide_eq_true_eq] at h
      change x.natAbs ≤ 2048 * (2 + 1)
      omega
    · change x.natAbs ≤ 2048 * (3 + 1)
      omega
  | add l r hl hr =>
    simp only [fits, Bool.and_eq_true] at ok
    have := hl ok.1.1
    have := hr ok.1.2
    have := Int.natAbs_add_le (l.source.eval .nil) (r.source.eval .nil)
    rw [IntSum.source, AxiomLang.Expr.eval, body, List.length_append, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega

/-- At the body cap this is attained by 31 copies of -8192. -/
theorem sum_bound {t : IntSum} {b : Bytes} (h : Wasm.lift b = some t) :
    (t.source.eval .nil : Int).natAbs ≤ 253952 := by
  have he := emit_lift h
  simp [emit] at he
  have := density t he.1.1
  omega

private theorem cont_nat (v : Int) : (cont v).toNat = (v % 128).toNat + 128 :=
  Nat.mod_eq_of_lt (by omega)

private theorem high_digit (v : Int) (lo : -1048576 ≤ v) (hi : v < 1048576) :
    sign7 (digit (v / 16384)) = v / 16384 := by
  have hd : (digit (v / 16384)).toNat = (v / 16384 % 128).toNat :=
    Nat.mod_eq_of_lt (by omega)
  unfold sign7
  rw [hd]
  split <;> omega

theorem read_triple {v : Int} (hn : ¬narrow v) (lo : -1048576 ≤ v) (hi : v < 1048576) :
    readWide (triple v) = some v := by
  have drop : (triple v).drop 31 = [65, cont v, cont (v / 128), digit (v / 16384), 11] := rfl
  have hv : ((cont v).toNat : Int) - 128 + 128 * (((cont (v / 128)).toNat : Int) - 128) +
      16384 * sign7 (digit (v / 16384)) = v := by
    rw [cont_nat, cont_nat, high_digit v lo hi]
    omega
  rw [readWide, drop]
  simp [hv, hn, encode, lo, hi]

private theorem read_exact {b : Bytes} {v : Int} (h : readWide b = some v) :
    ¬narrow v ∧ encode v = some b := by
  unfold readWide at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      assumption
    · contradiction
  · contradiction

private theorem old_rejects (v : Int) : Wasm.lift (triple v) = none := by
  have drop : (triple v).drop 31 = [65, cont v, cont (v / 128), digit (v / 16384), 11] := rfl
  have ge (x : Int) : ¬(cont x).toNat < 128 := by rw [cont_nat]; omega
  simp [Wasm.lift, drop, readBody, ge]

private theorem wide_cases {v : Int} {out : Bytes} (h : encode v = some out) :
    (narrow v ∧ emit (.lit v) = some out) ∨
    (¬narrow v ∧ -1048576 ≤ v ∧ v < 1048576 ∧ out = triple v) := by
  unfold encode at h
  split at h
  · exact .inl ⟨by assumption, h⟩
  · split at h
    · cases h
      exact .inr ⟨by assumption, by omega, by omega, rfl⟩
    · contradiction

theorem encode_feasible (v : Int) (lo : -1048576 ≤ v) (hi : v < 1048576) :
    ∃ out, encode v = some out := by
  unfold encode
  split
  · rename_i hn
    exact ⟨_, literal_feasible v hn.1 hn.2⟩
  · exact ⟨triple v, by simp [lo, hi]⟩

theorem lift_encode {v : Int} {out : Bytes} (h : encode v = some out) :
    Wide.lift out = some (.lit v) := by
  rcases wide_cases h with ⟨_, he⟩ | ⟨hn, lo, hi, rfl⟩
  · simp [Wide.lift, lift_emit he]
  · simp [Wide.lift, old_rejects, read_triple hn lo hi]

theorem run_lift {t : IntSum} {b : Bytes} (h : Wide.lift b = some t) :
    Wide.run b = some (t.source.eval .nil) := by
  unfold Wide.lift at h
  cases ho : Wasm.lift b with
  | some u =>
    rw [ho] at h
    cases h
    simp [Wide.run, run_emit (emit_lift ho)]
  | none =>
    rw [ho] at h
    cases hw : readWide b with
    | some v =>
      rw [hw] at h
      cases h
      simp [Wide.run, Wasm.run, ho, hw, IntSum.source, AxiomLang.Expr.eval]
    | none => rw [hw] at h; contradiction

theorem encode_size {v : Int} {out : Bytes} (h : encode v = some out) :
    out.length = if narrow v then (if small v then 34 else 35) else 36 := by
  rcases wide_cases h with ⟨hn, he⟩ | ⟨hn, _, _, rfl⟩
  · simp [hn, literal_size he]
  · simp only [hn, ↓reduceIte]
    rfl

private theorem body_lower (t : IntSum) : 2 ≤ (body t).length := by
  induction t with
  | lit x => rw [body, constant]; split <;> simp
  | add l r hl hr => simp only [body, List.length_append]; omega

theorem encode_minimum {v : Int} {out b : Bytes} (h : encode v = some out)
    (ok : Wide.run b = some v) :
    out.length ≤ b.length ∧ (out = b ∨ 37 ≤ b.length) := by
  unfold Wide.run at ok
  cases ho : Wasm.run b with
  | none =>
    rw [ho] at ok
    have hb := (read_exact ok).2
    rw [h] at hb
    cases hb
    exact ⟨Nat.le_refl _, .inl rfl⟩
  | some x =>
    rw [ho] at ok
    cases ok
    rcases wide_cases h with ⟨_, he⟩ | ⟨hn, _, _, rfl⟩
    · exact literal_minimum he ho
    obtain ⟨t, ht, _⟩ := Option.bind_eq_some_iff.mp ho
    have he := emit_lift ht
    have hv := Option.some.inj ((run_emit he).symm.trans ho)
    simp [emit] at he
    cases t with
    | lit y =>
      change y = v at hv
      subst y
      exact (hn (by simpa [fits, narrow] using he.1.1)).elim
    | add l r =>
      have len : 37 ≤ b.length := by
        rw [← he.2, frame_length, body, List.length_append, List.length_append]
        have := body_lower l
        have := body_lower r
        simp only [List.length_cons, List.length_nil]
        omega
      have lenOut : (triple v).length = 36 := rfl
      exact ⟨by rw [lenOut]; omega, .inr len⟩

theorem lift_range {t : IntSum} {b : Bytes} (h : Wide.lift b = some t) :
    -1048576 ≤ (t.source.eval .nil : Int) ∧ (t.source.eval .nil : Int) < 1048576 := by
  unfold Wide.lift at h
  cases ho : Wasm.lift b with
  | some u =>
    rw [ho] at h
    cases h
    exact (show ∀ v : Int, v.natAbs ≤ 253952 → -1048576 ≤ v ∧ v < 1048576 by
      intro v hv; omega) _ (sum_bound ho)
  | none =>
    rw [ho] at h
    cases hw : readWide b with
    | none => rw [hw] at h; contradiction
    | some v =>
      rw [hw] at h
      cases h
      obtain ⟨hn, he⟩ := read_exact hw
      rcases wide_cases he with ⟨h', _⟩ | ⟨_, lo, hi, _⟩
      · contradiction
      · exact ⟨lo, hi⟩

private theorem replay_value {c : Contract} {fuel k : Nat} {t : IntSum} {v : Int}
    (hr : replay c fuel t.lower [] = some (v, k)) : t.source.eval .nil = v := by
  obtain ⟨ops, done, _, _⟩ := replay_sound [] hr
  obtain ⟨u, hu, _, hv⟩ := lift_success (bits := encodeCode t.lower) (v := v)
    ⟨t.lower, c.maxStack, fuel, [], decodeCode_encodeCode _, ops,
      by simp [runEncoded_encodeCode, AxiomVM.run, done]⟩
  simp only [decodeCode_encodeCode, Option.bind_some, lift_lower, Option.some.injEq] at hu
  subst u
  exact hv

/-- No representability premise on the result. Every admitted tree folds. -/
theorem recompile_complete {c : Contract} {fuel k : Nat} {b : Bytes} {t : IntSum} {v : Int}
    (allow : c.allowReplacement = true) (timing : c.observeSteps = false)
    (ht : Wide.lift b = some t) (hr : replay c fuel t.lower [] = some (v, k)) :
    ∃ out, encode v = some out ∧ Wide.recompile c fuel b = some (out, k + 1) := by
  have range := lift_range ht
  rw [replay_value hr] at range
  obtain ⟨out, he⟩ := encode_feasible v range.1 range.2
  exact ⟨out, he, by simp [Wide.recompile, guard, allow, timing, ht, hr, he]⟩

theorem recompile_sound {c : Contract} {fuel f : Nat} {b out : Bytes}
    (env : List Value) (h : Wide.recompile c fuel b = some (out, f)) :
    c.allowReplacement = true ∧ c.observeSteps = false ∧
    ∃ t v k, Wide.lift b = some t ∧ f = k + 1 ∧ fuel = f + 2 * t.adds ∧
      WithinLimit c env fuel t.lower [] ∧
      runEncoded c.maxStack fuel env (encodeCode t.lower) = some (.inl (.ok (.int v))) ∧
      optimizeAll c.maxStack fuel (encodeCode t.lower) = some (literal v k) ∧
      checkedSum c (literal v k) = some (v, k) ∧
      Wide.run b = some v ∧ Wide.run out = some v ∧
      encode v = some out ∧ out.length ≤ b.length := by
  simp only [Wide.recompile, guard] at h
  split at h
  · rename_i policy
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at policy
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨dst, hd, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    have checked : checkedSum c (encodeCode t.lower, fuel) = some (v, k) := by
      simpa [checkedSum, decodeCode_encodeCode] using hr
    obtain ⟨vm, opt, post, _⟩ := checkedSum_sound env checked
    obtain ⟨_, done, _, safe⟩ := replay_sound env hr
    have cost := exec_fuel_exact _ _ _ _ _ _ _ done
    rw [lower_length] at cost
    have src := run_lift ht
    rw [replay_value hr] at src
    exact ⟨policy.1, policy.2, t, v, k, ht, rfl, by omega, safe, vm, opt, post, src,
      run_lift (lift_encode hd), hd, (encode_minimum hd src).1⟩
  · contradiction

/-- The previous successful proposals, including assigned fuel, are unchanged. -/
theorem retain_success {c : Contract} {fuel f : Nat} {b out : Bytes}
    (h : Wasm.recompile c fuel b = some (out, f)) :
    Wide.recompile c fuel b = some (out, f) := by
  simp only [Wasm.recompile, guard] at h
  split at h
  · rename_i policy
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨dst, hd, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    have hn : narrow v := by
      simp [emit, fits] at hd
      exact hd.1.1
    simp [Wide.recompile, guard, policy, Wide.lift, ht, hr, encode, hn, hd]
  · contradiction

/-- Rechecking a selected module cannot change its bytes or charge more fuel. -/
theorem recompile_idempotent {c : Contract} {fuel f : Nat} {b out : Bytes}
    (h : Wide.recompile c fuel b = some (out, f)) :
    Wide.recompile c f out = some (out, f) := by
  obtain ⟨allow, timing, _, v, k, _, rfl, _, _, _, _, checked, _, _, he, _⟩ :=
    recompile_sound [] h
  have hr : replay c (k + 1) (IntSum.lit v).lower [] = some (v, k) := by
    simpa [checkedSum, literal, decodeCode_encodeCode, IntSum.lower] using checked
  simp [Wide.recompile, guard, allow, timing, lift_encode he, hr, he]

end AxiomProofs.Recompile.Wasm.Wide
