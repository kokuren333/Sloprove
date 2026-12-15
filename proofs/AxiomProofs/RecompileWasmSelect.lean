import AxiomLang.RecompileWasmSelect
import AxiomProofs.RecompileWasmWide

/-! # Independent final-byte validation for the closed Wasm sum exit -/

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide

namespace AxiomProofs.Recompile.Wasm.Wide

/-- Ordinary execution of the lifted VM code, even when monitoring refuses. -/
def vmOutcome (c : Contract) (env : List Value) (p : Request) :=
  (Wide.lift p.1).map fun t => runEncoded c.maxStack p.2 env (encodeCode t.lower)

theorem monitor_sound {c : Contract} {p : Request} {v : Int} {k : Nat}
    (env : List Value) (h : monitor c p = some (v, k)) :
    Wide.run p.1 = some v ∧ vmOutcome c env p = some (some (.inl (.ok (.int v)))) ∧
    ∃ t, Wide.lift p.1 = some t ∧ t.source.eval .nil = v ∧
      p.2 = 2 * t.adds + 1 + k ∧ WithinLimit c env p.2 t.lower [] := by
  obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ops, done, _, safe⟩ := replay_sound env hr
  have vm : runEncoded c.maxStack p.2 env (encodeCode t.lower) = some (.inl (.ok (.int v))) :=
    by simp [runEncoded_encodeCode, AxiomVM.run, done]
  obtain ⟨u, hu, _, hv⟩ := lift_success (bits := encodeCode t.lower) (v := v)
    ⟨t.lower, c.maxStack, p.2, env, decodeCode_encodeCode _, ops, vm⟩
  simp only [decodeCode_encodeCode, Option.bind_some, lift_lower, Option.some.injEq] at hu
  subst u
  have hf := exec_fuel_exact _ _ _ _ _ _ _ done
  rw [lower_length] at hf
  exact ⟨by rw [run_lift ht, hv], by simp [vmOutcome, ht, vm], t, ht, hv, by omega, safe⟩

theorem accepts_spec (c : Contract) (ref candidate : Request) :
    accepts c ref candidate = true ↔
      c.allowReplacement = true ∧ c.observeSteps = false ∧ candidate.1.length ≤ 36 ∧
      candidate.1.length < ref.1.length ∧ ∃ result, monitor c ref = some result ∧
        monitor c candidate = some result := by
  have cap : min 37 candidate.1.length ≤ 36 ↔ candidate.1.length ≤ 36 := by
    omega
  cases h : monitor c ref <;> simp [accepts, h, cap, and_assoc, and_comm, and_left_comm]

private theorem short_unique {c : Contract} {p : Request} {v : Int} {k : Nat}
    {out : Bytes} (he : encode v = some out) (hp : monitor c p = some (v, k))
    (len : p.1.length ≤ 36) : p = (out, k + 1) := by
  obtain ⟨ok, _, t, ht, _, hf, _⟩ := monitor_sound [] hp
  have eq : out = p.1 := (encode_minimum he ok).2.resolve_right (by omega)
  rw [← eq, lift_encode he] at ht
  cases ht
  rw [IntSum.adds] at hf
  exact Prod.ext eq.symm (show p.2 = k + 1 by omega)

private theorem recompile_checks {c : Contract} {ref candidate : Request}
    (h : Wide.recompile c ref.2 ref.1 = some candidate) :
    c.allowReplacement = true ∧ c.observeSteps = false ∧ candidate.1.length ≤ 36 ∧
    ∃ v k, monitor c ref = some (v, k) ∧ monitor c candidate = some (v, k) ∧
      encode v = some candidate.1 ∧ candidate.2 = k + 1 := by
  simp only [Wide.recompile, guard] at h
  split at h
  · rename_i policy
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at policy
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨out, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have checked : checkedSum c (encodeCode t.lower, ref.2) = some (v, k) := by
      simpa [checkedSum, decodeCode_encodeCode] using hr
    have post := (checkedSum_sound [] checked).2.2.1
    have len : out.length ≤ 36 := by
      rw [encode_size he]
      split
      · split <;> decide
      · decide
    refine ⟨policy.1, policy.2, len, v, k, by simp [monitor, ht, hr], ?_, he, rfl⟩
    simpa [monitor, lift_encode he, checkedSum, literal, decodeCode_encodeCode,
      IntSum.lower] using post
  · contradiction

/-- Characterization against the generator, which the selector never calls. -/
theorem accepts_iff (c : Contract) (ref candidate : Request) :
    accepts c ref candidate = true ↔
      Wide.recompile c ref.2 ref.1 = some candidate ∧ candidate.1.length < ref.1.length := by
  rw [accepts_spec]
  constructor
  · rintro ⟨allow, timing, len, lt, ⟨v, k⟩, hr, hp⟩
    obtain ⟨t, ht, replayed⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨out, he, h⟩ := recompile_complete allow timing ht replayed
    exact ⟨by rw [short_unique he hp len]; exact h, lt⟩
  · rintro ⟨h, lt⟩
    obtain ⟨allow, timing, len, v, k, hr, hp, _, _⟩ := recompile_checks h
    exact ⟨allow, timing, len, lt, (v, k), hr, hp⟩

/-- Every proposal, including malformed input, a denied policy and VM traps. -/
theorem select_preserves (c : Contract) (ref candidate : Request) (env : List Value) :
    let chosen := Wide.select c ref candidate
    monitor c chosen = monitor c ref ∧ Wide.run chosen.1 = Wide.run ref.1 ∧
      vmOutcome c env chosen = vmOutcome c env ref := by
  dsimp only [Wide.select]
  split
  · rename_i h
    obtain ⟨_, _, _, _, ⟨v, k⟩, hr, hp⟩ := (accepts_spec ..).mp h
    obtain ⟨wr, vr, _⟩ := monitor_sound env hr
    obtain ⟨wp, vp, _⟩ := monitor_sound env hp
    exact ⟨hp.trans hr.symm, wp.trans wr.symm, vp.trans vr.symm⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The incumbent optimum passes through selection, including size ties. -/
theorem select_recompile {c : Contract} {ref candidate : Request}
    (h : Wide.recompile c ref.2 ref.1 = some candidate) :
    Wide.select c ref candidate = candidate := by
  by_cases lt : candidate.1.length < ref.1.length
  · simp [Wide.select, (accepts_iff ..).mpr ⟨h, lt⟩]
  · obtain ⟨_, _, len, v, k, hr, _, he, hf⟩ := recompile_checks h
    have same : ref = candidate := by
      rw [short_unique he hr (by omega)]
      exact Prod.ext rfl hf.symm
    rw [same]
    simp [Wide.select]

/-- Fix both the hosted contract and spare fuel. The generator attains
the unique feasible minimum even after independent selection. -/
theorem select_minimum {c : Contract} {ref : Request} {v : Int} {k : Nat}
    (allow : c.allowReplacement = true) (timing : c.observeSteps = false)
    (hr : monitor c ref = some (v, k)) :
    ∃ best, Wide.recompile c ref.2 ref.1 = some best ∧
      Wide.select c ref best = best ∧ monitor c best = some (v, k) ∧
      best.2 = k + 1 ∧
      best.1.length = (if narrow v then (if small v then 34 else 35) else 36) ∧
      ∀ p, monitor c p = some (v, k) → p = best ∨ best.1.length < p.1.length := by
  obtain ⟨t, ht, replayed⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨out, he, h⟩ := recompile_complete allow timing ht replayed
  have chosen := select_recompile (ref := ref) h
  have same := (select_preserves c ref (out, k + 1) []).1
  rw [chosen] at same
  refine ⟨(out, k + 1), h, chosen, same.trans hr, rfl, encode_size he, ?_⟩
  intro p hp
  by_cases len : p.1.length ≤ 36
  · exact .inl (short_unique he hp len)
  · right
    change out.length < p.1.length
    have bound := (recompile_checks (ref := ref) h).2.2.1
    exact Nat.lt_of_le_of_lt bound (Nat.lt_of_not_ge len)

end AxiomProofs.Recompile.Wasm.Wide
