import AxiomLang.RecompilePareto
import AxiomProofs.RecompileWasmSelect

/-! # Soundness and coverage of independently checked Pareto fronts -/

open Recompile Recompile.Pareto Recompile.Wasm.Wide

namespace AxiomProofs.Recompile.Pareto

variable {α : Type} {n : Nat} {check : α → Option (Cost n)} {pool : List α}

theorem dominates_iff (a b : Cost n) :
    dominates a b = true ↔ (∀ i, a i ≤ b i) ∧ ∃ i, a i < b i := by
  simp [dominates]

private theorem trans {a b c : Cost n} (hab : dominates a b) (hbc : dominates b c) :
    dominates a c := by
  obtain ⟨ab, i, lt⟩ := (dominates_iff ..).mp hab
  have bc := ((dominates_iff ..).mp hbc).1
  exact (dominates_iff ..).mpr ⟨fun j => Int.le_trans (ab j) (bc j),
    i, Int.lt_of_lt_of_le lt (bc i)⟩

private theorem irrefl (a : Cost n) : ¬ dominates a a := by
  simp [dominates_iff]

theorem validated_iff {x : α} {a : Cost n} :
    (x, a) ∈ validated check pool ↔ x ∈ pool ∧ check x = some a := by
  simp [validated, List.mem_filterMap, Option.map_eq_some_iff]

/-- Membership is exact even for distinct artifacts with equal vectors. -/
theorem frontier_iff {x : α} :
    x ∈ frontier check pool ↔ x ∈ pool ∧ ∃ a, check x = some a ∧
      ∀ y ∈ pool, ∀ b, check y = some b → ¬ dominates b a := by
  simp only [frontier, List.mem_map, List.mem_filter, Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨⟨x, a⟩, ⟨hx, best⟩, rfl⟩
    obtain ⟨mem, ok⟩ := validated_iff.mp hx
    exact ⟨mem, a, ok, fun y hy b hb => best (y, b) (validated_iff.mpr ⟨hy, hb⟩)⟩
  · rintro ⟨mem, a, ok, best⟩
    refine ⟨(x, a), ⟨validated_iff.mpr ⟨mem, ok⟩, ?_⟩, rfl⟩
    rintro ⟨y, b⟩ hy
    obtain ⟨inPool, valid⟩ := validated_iff.mp hy
    exact best y inPool b valid

theorem infeasible {x : α} (h : check x = none) : x ∉ frontier check pool := by
  simp [frontier_iff, h]

theorem first_sound {x : α} (h : first? check pool = some x) :
    x ∈ pool ∧ ∃ a, check x = some a ∧
      ∀ y ∈ pool, ∀ b, check y = some b → ¬ dominates b a :=
  frontier_iff.mp (List.mem_of_mem_head? h)

/-- Search a finite list starting with a challenger. If the head beats it,
search the tail from that head. Transitivity rules out a later reversal. -/
private theorem undefeated (xs : List (α × Cost n)) (x : α × Cost n) :
    ∃ y, (y = x ∨ (y ∈ xs ∧ dominates y.2 x.2)) ∧
      ∀ z ∈ xs, ¬ dominates z.2 y.2 := by
  induction xs generalizing x with
  | nil => exact ⟨x, .inl rfl, by simp⟩
  | cons a rest ih =>
    by_cases h : dominates a.2 x.2
    · obtain ⟨y, hy, best⟩ := ih a
      refine ⟨y, .inr ?_, ?_⟩
      · rcases hy with rfl | ⟨mem, lt⟩
        · exact ⟨List.mem_cons_self, h⟩
        · exact ⟨List.mem_cons_of_mem _ mem, trans lt h⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · rcases hy with rfl | ⟨_, lt⟩
          · exact irrefl _
          · exact fun bad => irrefl _ (trans lt bad)
        · exact best z mem
    · obtain ⟨y, hy, best⟩ := ih x
      refine ⟨y, ?_, ?_⟩
      · exact hy.imp_right fun p => ⟨List.mem_cons_of_mem _ p.1, p.2⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · rcases hy with rfl | ⟨_, lt⟩
          · exact h
          · exact fun bad => h (trans bad lt)
        · exact best z mem

/-- Strict coverage by a survivor, even after a chain of eliminations. -/
theorem discarded_covered {x : α} {a : Cost n} (mem : x ∈ pool)
    (ok : check x = some a) (lost : x ∉ frontier check pool) :
    ∃ y ∈ frontier check pool, ∃ b, check y = some b ∧ dominates b a := by
  obtain ⟨⟨y,b⟩, hy, best⟩ := undefeated (validated check pool) (x,a)
  have top : ∀ z ∈ pool, ∀ d, check z = some d → ¬ dominates d b :=
    fun z hz d hd => best (z,d) (validated_iff.mpr ⟨hz, hd⟩)
  rcases hy with eq | ⟨valid, lt⟩
  · cases eq
    exact False.elim (lost (frontier_iff.mpr ⟨mem, a, ok, top⟩))
  · obtain ⟨inPool, checked⟩ := validated_iff.mp valid
    exact ⟨y, frontier_iff.mpr ⟨inPool, b, checked, top⟩, b, checked, lt⟩

theorem first_none_iff :
    first? check pool = none ↔ ∀ x ∈ pool, check x = none := by
  rw [first?, List.head?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro empty x hx
    cases h : check x with
    | none => rfl
    | some a =>
      obtain ⟨y, hy, _⟩ := discarded_covered hx h (empty x)
      exact False.elim (empty y hy)
  · intro all x hx
    exact infeasible (all x (frontier_iff.mp hx).1) hx

/-- Checking a coordinate lower bound on survivors suffices for the pool. -/
theorem lower_iff (i : Fin n) (k : Int) :
    (∀ x ∈ frontier check pool, ∀ a, check x = some a → k ≤ a i) ↔
    (∀ x ∈ pool, ∀ a, check x = some a → k ≤ a i) := by
  constructor
  · intro lower x hx a ha
    by_cases kept : x ∈ frontier check pool
    · exact lower x kept a ha
    obtain ⟨y, hy, b, hb, lt⟩ := discarded_covered hx ha kept
    exact Int.le_trans (lower y hy b hb) (((dominates_iff ..).mp lt).1 i)
  · exact fun lower x hx => lower x (frontier_iff.mp hx).1

variable {c : Contract} {ref p : Request} {ps : List Request}

theorem offline_iff {a : Cost 2} :
    offline c ref p = some a ↔
      c.allowReplacement = true ∧ c.observeSteps = false ∧ p.2 ≤ ref.2 ∧
      p.1.length < ref.1.length ∧ costs p = a ∧
      ∃ r, monitor c ref = some r ∧ monitor c p = some r := by
  cases ha : c.allowReplacement <;> cases ht : c.observeSteps <;>
    cases h : monitor c ref <;> simp [offline, ha, ht, h, and_assoc, and_comm, and_left_comm]

/-- Every offline survivor independently preserves the signed observation
and spare fuel, and the VM result for every environment. -/
theorem offline_sound (env : List AxiomVM.Value) (h : p ∈ frontier (offline c ref) ps) :
    (∃ r, monitor c ref = some r ∧ monitor c p = some r) ∧
    run p.1 = run ref.1 ∧ Wasm.Wide.vmOutcome c env p = Wasm.Wide.vmOutcome c env ref := by
  obtain ⟨_, _, ok, _⟩ := frontier_iff.mp h
  obtain ⟨_, _, _, _, _, ⟨v,k⟩, hr, hp⟩ := offline_iff.mp ok
  obtain ⟨wr, vr, _⟩ := Wasm.Wide.monitor_sound env hr
  obtain ⟨wp, vp, _⟩ := Wasm.Wide.monitor_sound env hp
  exact ⟨⟨(v,k), hr, hp⟩, wp.trans wr.symm, vp.trans vr.symm⟩

/-- Under the unchanged replacement policy there can only be a single
distinct accepted request. A missing optimum never triggers fallback. -/
theorem first_replacement_iff :
    first? (replacement c ref) ps = some p ↔
      p ∈ ps ∧ recompile c ref.2 ref.1 = some p ∧ p.1.length < ref.1.length := by
  have valid : ∀ x a, replacement c ref x = some a →
      recompile c ref.2 ref.1 = some x ∧ x.1.length < ref.1.length := by
    intro x a h
    unfold replacement at h
    split at h
    · exact (Wasm.Wide.accepts_iff ..).mp (by assumption)
    · contradiction
  constructor
  · intro h
    obtain ⟨mem, a, ok, _⟩ := first_sound h
    exact ⟨mem, valid p a ok⟩
  · rintro ⟨mem, hp⟩
    cases h : first? (replacement c ref) ps with
    | none =>
      have bad := first_none_iff.mp h p mem
      simp [replacement, (Wasm.Wide.accepts_iff ..).mpr hp] at bad
    | some q =>
      obtain ⟨_, a, ok, _⟩ := first_sound h
      exact (valid q a ok).1.symm.trans hp.1

end AxiomProofs.Recompile.Pareto
