import AxiomLang.RecompileWasm
import AxiomProofs.RecompileAdmission

/-! # Exact Wasm lifting, signed evaluation and checked recompilation -/

open AxiomVM Recompile Recompile.Wasm

namespace AxiomProofs.Recompile.Wasm

private theorem digit_nat (x : Int) : (digit x).toNat = (x % 128).toNat := by
  unfold digit
  exact Nat.mod_eq_of_lt (by omega)

private theorem digit_signed {x : Int} (lo : -64 ≤ x) (hi : x < 64) :
    sign7 (digit x) = x := by
  unfold sign7
  rw [digit_nat]
  split <;> omega

private theorem read_constant {α : Type} (push : Int → α) (plus : α → α → α)
    (tail : Bytes) (s : List α) (x : Int) (lo : -8192 ≤ x) (hi : x < 8192) :
    readBody push plus (constant x ++ tail) s = readBody push plus tail (push x :: s) := by
  unfold constant
  split
  · rename_i hs
    simp only [small, decide_eq_true_eq] at hs
    have h : (digit x).toNat < 128 := by rw [digit_nat]; omega
    cases tail <;> simp only [List.cons_append, List.nil_append, readBody, h, ite_true,
      digit_signed hs.1 hs.2]
  · have h : (UInt8.ofNat ((x % 128).toNat + 128)).toNat = (x % 128).toNat + 128 := by
      exact Nat.mod_eq_of_lt (by omega)
    have hd : (digit (x / 128)).toNat < 128 := by rw [digit_nat]; omega
    have hx : (((x % 128).toNat + 128 : Nat) : Int) - 128 + 128 * sign7 (digit (x / 128)) = x := by
      rw [digit_signed (by omega) (by omega)]
      omega
    simp only [List.cons_append, List.nil_append, readBody, h, show ¬ (x % 128).toNat + 128 < 128 by omega,
      ite_false, hd, ite_true, hx]

private theorem read_tree (t : IntSum) (ok : fits t = true) (tail : Bytes) (s : List IntSum) :
    readBody IntSum.lit IntSum.add (body t ++ tail) s =
      readBody IntSum.lit IntSum.add tail (t :: s) := by
  induction t generalizing s tail with
  | lit x =>
    simp only [fits, decide_eq_true_eq] at ok
    exact read_constant _ _ _ _ x ok.1 ok.2
  | add l r hl hr =>
    simp only [fits, Bool.and_eq_true] at ok
    rw [body, List.append_assoc, List.append_assoc, hl ok.1.1, hr ok.1.2]
    rfl

private theorem add32_exact (l r : Int) (h : -2147483648 ≤ l + r ∧ l + r < 2147483648) :
    add32 l r = l + r := by
  unfold add32
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem read_value (t : IntSum) (ok : fits t = true) (tail : Bytes) (s : List Int) :
    readBody id add32 (body t ++ tail) s =
      readBody id add32 tail (t.source.eval .nil :: s) := by
  induction t generalizing s tail with
  | lit x =>
    simp only [fits, decide_eq_true_eq] at ok
    exact read_constant id add32 _ _ x ok.1 ok.2
  | add l r hl hr =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [body, List.append_assoc, List.append_assoc, hl ok.1.1, hr ok.1.2]
    have he : add32 (l.source.eval .nil) (r.source.eval .nil) =
        l.source.eval .nil + r.source.eval .nil := by
      exact add32_exact _ _ ok.2
    rw [List.cons_append, List.nil_append, readBody, he]
    rfl

theorem frame_length (ops : Bytes) : (frame ops).length = 32 + ops.length := by
  have hh : header.length = 27 := rfl
  simp only [frame, List.length_append, List.length_cons, List.length_nil, hh]
  omega

private theorem emitted {t : IntSum} {b : Bytes} (h : emit t = some b) :
    fits t = true ∧ (body t).length ≤ 123 ∧ b = frame (body t) := by
  simp [emit] at h
  exact ⟨h.1.1, h.1.2, h.2.symm⟩

theorem lift_emit {t : IntSum} {b : Bytes} (h : emit t = some b) : lift b = some t := by
  obtain ⟨ok, size, rfl⟩ := emitted h
  have len : (frame (body t)).length ≤ 155 := by rw [frame_length]; omega
  have drop : (frame (body t)).drop 31 = body t ++ [11] := rfl
  simp [lift, guard, Nat.min_eq_right (show (frame (body t)).length ≤ 156 by omega),
    len, drop, read_tree t ok, readBody, h]

theorem emit_lift {t : IntSum} {b : Bytes} (h : lift b = some t) : emit t = some b := by
  simp [lift, guard] at h
  split at h
  · rw [Option.bind_some] at h
    obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp h
    split at hu
    · cases hu
      assumption
    · contradiction
  · contradiction

theorem run_emit {t : IntSum} {b : Bytes} (h : emit t = some b) :
    Recompile.Wasm.run b = some (t.source.eval .nil) := by
  rw [Recompile.Wasm.run, lift_emit h, Option.bind_some]
  obtain ⟨ok, _, rfl⟩ := emitted h
  change readBody id add32 (body t ++ [11]) [] = _
  rw [read_value t ok]
  rfl

private theorem body_min (t : IntSum) : 2 ≤ (body t).length := by
  induction t with
  | lit x => rw [body, constant]; split <;> simp
  | add l r hl hr =>
    simp only [body, List.length_append]
    omega

theorem literal_feasible (v : Int) (lo : -8192 ≤ v) (hi : v < 8192) :
    emit (.lit v) = some (frame (constant v)) := by
  have size : (constant v).length ≤ 123 := by unfold constant; split <;> simp
  simp [emit, fits, body, lo, hi, size]

theorem literal_size {v : Int} {out : Bytes} (h : emit (.lit v) = some out) :
    out.length = if small v then 34 else 35 := by
  rw [(emitted h).2.2, frame_length, body, constant]
  split <;> rfl

/-- Compare complete accepted modules, including their section sizes.
A different tree necessarily uses at least two constants and an add. -/
theorem literal_minimum {v : Int} {out : Bytes} (h : emit (.lit v) = some out)
    {other : Bytes} (ok : Recompile.Wasm.run other = some v) :
    out.length ≤ other.length ∧ (out = other ∨ 37 ≤ other.length) := by
  obtain ⟨t, ht, _⟩ := Option.bind_eq_some_iff.mp ok
  have he := emit_lift ht
  have hv := Option.some.inj ((run_emit he).symm.trans ok)
  cases t with
  | lit x =>
    change x = v at hv
    subst x
    rw [h] at he
    cases he
    exact ⟨Nat.le_refl _, .inl rfl⟩
  | add l r =>
    have len : 37 ≤ other.length := by
      rw [(emitted he).2.2, frame_length, body, List.length_append, List.length_append]
      have := body_min l
      have := body_min r
      simp only [List.length_cons, List.length_nil]
      omega
    refine ⟨?_, .inr len⟩
    rw [literal_size h]
    split <;> omega

theorem recompile_emitted {c : Contract} {fuel k : Nat} {t : IntSum} {b : Bytes} {v : Int}
    (allow : c.allowReplacement = true) (timing : c.observeSteps = false)
    (h : emit t = some b) (ok : replay c fuel t.lower [] = some (v, k))
    (lo : -8192 ≤ v) (hi : v < 8192) :
    recompile c fuel b = some (frame (constant v), k + 1) := by
  simp [recompile, allow, timing, guard, lift_emit h, ok, literal_feasible v lo hi]

/-- Each success connects the input bytes to the actual VM and the existing
optimizer. The output has the same signed result and spare VM fuel. -/
theorem recompile_sound {c : Contract} {fuel f : Nat} {b out : Bytes}
    (env : List Value) (h : recompile c fuel b = some (out, f)) :
    c.allowReplacement = true ∧ c.observeSteps = false ∧
    ∃ t v k, lift b = some t ∧ f = k + 1 ∧ fuel = f + 2 * t.adds ∧
      WithinLimit c env fuel t.lower [] ∧
      runEncoded c.maxStack fuel env (encodeCode t.lower) = some (.inl (.ok (.int v))) ∧
      optimizeAll c.maxStack fuel (encodeCode t.lower) = some (literal v k) ∧
      checkedSum c (literal v k) = some (v, k) ∧
      Recompile.Wasm.run b = some v ∧ Recompile.Wasm.run out = some v ∧
      emit (.lit v) = some out ∧ out.length ≤ b.length := by
  simp only [recompile, guard] at h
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
    obtain ⟨ops, done, _, safe⟩ := replay_sound env hr
    have cost := exec_fuel_exact _ _ _ _ _ _ _ done
    rw [lower_length] at cost
    obtain ⟨u, hu, _, hv⟩ := lift_success ⟨t.lower, c.maxStack, fuel, env,
      decodeCode_encodeCode _, ops, vm⟩
    simp only [decodeCode_encodeCode, Option.bind_some, lift_lower, Option.some.injEq] at hu
    subst u
    have src := run_emit (emit_lift ht)
    rw [hv] at src
    exact ⟨policy.1, policy.2, t, v, k, ht, rfl, by omega, safe, vm, opt, post, src, run_emit hd,
      hd, (literal_minimum hd src).1⟩
  · contradiction

end AxiomProofs.Recompile.Wasm
