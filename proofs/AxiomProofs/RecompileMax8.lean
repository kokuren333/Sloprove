import AxiomLang.RecompileMax8
import AxiomProofs.RecompilePool
import AxiomProofs.RecompilePareto

open Recompile.Max8

namespace AxiomProofs.Recompile.Max8

theorem balanced_eq_reference (w : Window) : balanced w = reference w := by
  simp only [balanced, reference, pairs, serial, Plan.eval, Int.max_assoc]

theorem checked_eq_reference (xs : Array Int32) (start : Nat) :
    checked xs start = referenceAt xs start := by
  simp only [checked, referenceAt, funext balanced_eq_reference]

theorem rejected_iff (xs : Array Int32) (start : Nat) :
    checked xs start = none ↔ xs.size < start + 8 := by
  unfold checked window
  split <;> simp <;> omega

private theorem eval_le (w : Window) (p : Plan) (v : Int) :
    p.eval w ≤ v ↔ ∀ i ∈ p.offsets, (w i).toInt ≤ v := by
  induction p with
  | read i => simp [Plan.eval, Plan.offsets]
  | join a b ha hb =>
    simp only [Plan.eval, Plan.offsets, Int.max_le, ha, hb, List.forall_mem_append]

private theorem attained (w : Window) (p : Plan) :
    ∃ i, p.eval w = (w i).toInt := by
  induction p with
  | read i => exact ⟨i, rfl⟩
  | join a b ha hb =>
    rw [Plan.eval, Int.max_def]
    split <;> assumption

/-- Accepted results are attained and bound every signed sample in the requested range. -/
theorem checked_maximum (xs : Array Int32) (start : Nat) (h : start + 8 ≤ xs.size) :
    ∃ j : Fin 8, checked xs start = some xs[start + j.val].toInt ∧
      ∀ i : Fin 8, xs[start + i.val].toInt ≤ xs[start + j.val].toInt := by
  let w : Window := fun i => xs[start + i.val]
  obtain ⟨j, hj⟩ := attained w pairs
  refine ⟨j, ?_, ?_⟩
  · rw [checked, window, dite_eq_left h]
    exact congrArg some hj
  · intro i
    change (w i).toInt ≤ (w j).toInt
    rw [← hj]
    have all : ∀ k : Fin 8, k ∈ pairs.offsets := by decide
    exact (eval_le w pairs _).mp (Int.le_refl _) i (all i)

theorem resources :
    serial.offsets = [0,1,2,3,4,5,6,7] ∧ pairs.offsets = serial.offsets ∧
    (serial.gates, serial.depth, serial.peak) = (7,7,2) ∧
    (pairs.gates, pairs.depth, pairs.peak) = (7,3,4) := by decide

private theorem count (p : Plan) : p.offsets.length = p.gates + 1 := by
  induction p with
  | read => rfl
  | join a b ha hb =>
    simp only [Plan.offsets, List.length_append, Plan.gates, ha, hb]
    omega

theorem fits_iff (p : Plan) (slots fuel live : Nat) :
    fits p slots fuel live ↔ p.offsets = serial.offsets ∧
      3 ≤ slots ∧ 42 ≤ fuel ∧ p.peak ≤ live := by
  simp only [fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases h : p.offsets = serial.offsets
  · have hc := count p
    rw [h, resources.1] at hc
    have hg : p.gates = 7 := by simpa using hc.symm
    simp [h, hg, and_assoc]
  · simp [h]

theorem replay_eq_eval (w : Window) (p : Plan) : p.replay w = some (p.eval w) := by
  induction p with
  | read => rfl
  | join a b ha hb =>
    have gate := Pool.run_bits .direct (a.eval w) (b.eval w) 3 0 (by decide)
    change AxiomVM.runEncoded 3 6 _ _ = _ at gate
    simp only [Plan.replay, ha, hb, Option.bind_eq_bind, Option.bind_some,
      gate, Recompile.Pool.pool, Plan.eval]

/-- A failed structural or budget check grants no alternate execution. -/
theorem runVM_exact (p : Plan) (slots fuel live : Nat) (xs : Array Int32) (start : Nat) :
    runVM p slots fuel live xs start =
      if fits p slots fuel live then referenceAt xs start else none := by
  by_cases ok : fits p slots fuel live
  · have ho := ((fits_iff ..).mp ok).1
    have eq (w : Window) : p.eval w = reference w := by
      apply Int.le_antisymm
      · rw [eval_le, ho, ← eval_le]
        exact Int.le_refl _
      · rw [reference, eval_le, ← ho, ← eval_le]
        exact Int.le_refl _
    cases hw : window xs start <;> simp [runVM, ok, hw, referenceAt, guard, replay_eq_eval, eq]
  · simp [runVM, ok, guard]

open _root_.Recompile.Pareto AxiomProofs.Recompile.Pareto

variable {live : Nat} {ps : List Plan} {p : Plan} {a : Cost 2}

private theorem eligible (ha : offlineCost live p = some a) (xs : Array Int32) (s : Nat) :
    runVM p 3 42 live xs s = referenceAt xs s := by
  have ok : fits p 3 42 live := by
    unfold offlineCost at ha
    split at ha
    · assumption
    · contradiction
  rw [runVM_exact, ite_eq_left ok]

theorem chosen (h : first? (offlineCost live) ps = some p) :
    p ∈ ps ∧ (∀ xs s, runVM p 3 42 live xs s = referenceAt xs s) ∧
    ∃ c, offlineCost live p = some c ∧
      ∀ q ∈ ps, ∀ b, offlineCost live q = some b → ¬ dominates b c := by
  obtain ⟨mem, c, hc, best⟩ := first_sound h
  exact ⟨mem, eligible hc, c, hc, best⟩

theorem covered (mem : p ∈ ps) (ok : offlineCost live p = some a)
    (lost : p ∉ frontier (offlineCost live) ps) :
    ∃ q ∈ frontier (offlineCost live) ps, (∀ xs s, runVM q 3 42 live xs s = referenceAt xs s) ∧
      ∃ b, offlineCost live q = some b ∧ dominates b a := by
  obtain ⟨q, kept, b, hb, better⟩ := discarded_covered mem ok lost
  exact ⟨q, kept, eligible hb, b, hb, better⟩

end AxiomProofs.Recompile.Max8
