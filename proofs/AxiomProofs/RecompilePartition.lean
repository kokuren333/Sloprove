import AxiomLang.RecompilePartition
import AxiomProofs.RecompilePareto

/-! Local Pareto summaries preserve order and multiplicity and minimize
the number of candidates sent to a second frontier pass. -/

open Recompile.Pareto

namespace AxiomProofs.Recompile.Pareto

variable {α : Type} {n : Nat} (check : α → Option (Cost n))

private def keep (xs : List α) (x : α) : Bool :=
  match check x with
  | none => false
  | some a => !(validated check xs).any fun y => dominates y.2 a

private theorem as_filter (xs : List α) :
    frontier check xs = xs.filter (keep check xs) := by
  simp only [frontier, validated, List.filter_filterMap, List.map_filterMap]
  rw [← List.filterMap_eq_filter]
  congr 1
  funext x
  cases h : check x <;> simp [keep, h, validated, Option.guard, Option.filter] <;> split <;> rfl

private theorem keep_iff {x : α} {xs : List α} (hx : x ∈ xs) :
    keep check xs x ↔ x ∈ frontier check xs := by
  rw [as_filter, List.mem_filter, and_iff_right hx]

private theorem collected {x : α} {bs : List (List α)} (hx : x ∈ collect check bs) :
    x ∈ bs.flatten := by
  obtain ⟨xs, hxs, h⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatten.mpr ⟨xs, hxs, (frontier_iff.mp h).1⟩

private theorem local_best {x : α} {xs : List α} {bs : List (List α)}
    (hxs : xs ∈ bs) (hx : x ∈ xs) (best : x ∈ frontier check bs.flatten) :
    x ∈ frontier check xs := by
  obtain ⟨_, a, ok, top⟩ := frontier_iff.mp best
  exact frontier_iff.mpr ⟨hx, a, ok, fun y hy => top y (List.mem_flatten.mpr ⟨xs,hxs,hy⟩)⟩

private theorem dominates_chain {a b c : Cost n} (ab : dominates a b)
    (bc : dominates b c) : dominates a c := by
  obtain ⟨le, i, lt⟩ := (dominates_iff ..).mp ab
  have le' := ((dominates_iff ..).mp bc).1
  exact (dominates_iff ..).mpr ⟨fun j => Int.le_trans (le j) (le' j),
    i, Int.lt_of_lt_of_le lt (le' i)⟩

private theorem same_test (bs : List (List α)) (x : α) (hx : x ∈ collect check bs) :
    keep check (collect check bs) x = keep check bs.flatten x := by
  apply Bool.eq_iff_iff.mpr
  rw [keep_iff check hx, keep_iff check (collected check hx), frontier_iff, frontier_iff]
  constructor
  · rintro ⟨_, a, ok, top⟩
    refine ⟨collected check hx, a, ok, ?_⟩
    intro y hy b valid lt
    obtain ⟨ys, hys, mem⟩ := List.mem_flatten.mp hy
    by_cases h : y ∈ frontier check ys
    · exact top y (List.mem_flatMap.mpr ⟨ys,hys,h⟩) b valid lt
    obtain ⟨z, hz, c, hc, better⟩ := discarded_covered mem valid h
    exact top z (List.mem_flatMap.mpr ⟨ys,hys,hz⟩) c hc (dominates_chain better lt)
  · rintro ⟨_, a, ok, top⟩
    exact ⟨hx, a, ok, fun y hy => top y (collected check hy)⟩

/-- Equality of the actual lists, even for empty batches and duplicate ties. -/
theorem partitioned_eq (bs : List (List α)) :
    partitioned check bs = frontier check bs.flatten := by
  rw [partitioned, as_filter, List.filter_congr (same_test check bs), as_filter,
    collect, List.filter_flatMap, List.flatMap_def, List.filter_flatten]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro xs hxs
  rw [as_filter, List.filter_filter]
  apply List.filter_congr
  intro x hx
  by_cases h : keep check bs.flatten x
  · have hx' := (keep_iff check (List.mem_flatten.mpr ⟨xs,hxs,hx⟩)).mp h
    simp [h, (keep_iff check hx).mpr (local_best check hxs hx hx')]
  · simp [h]

/-- Exact criterion for reusing a batch in an arbitrary ordered context. -/
theorem context_iff (xs ys : List α) :
    (∀ left right, frontier check (left ++ ys ++ right) =
      frontier check (left ++ xs ++ right)) ↔
    frontier check ys = frontier check xs := by
  constructor
  · intro h
    simpa using h [] []
  · intro h left right
    have regroup (zs : List α) :
        frontier check (left ++ zs ++ right) =
        frontier check (frontier check left ++ frontier check zs ++ frontier check right) := by
      simpa [partitioned, collect] using (partitioned_eq check [left, zs, right]).symm
    rw [regroup ys, regroup xs, h]

/-- By context_iff it suffices to check the batch in isolation. The bound
counts raw list entries for a decoder that only reruns frontier. -/
theorem summary_minimum (xs : List α) :
    frontier check (frontier check xs) = frontier check xs ∧
    ∀ ys, frontier check ys = frontier check xs →
      (frontier check xs).length ≤ ys.length ∧
      ((frontier check xs).length = ys.length → ys = frontier check xs) := by
  constructor
  · simpa [partitioned, collect] using partitioned_eq check [xs]
  intro ys h
  rw [← h, as_filter]
  exact ⟨List.length_filter_le .., fun eq =>
    (List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp eq)).symm⟩

end AxiomProofs.Recompile.Pareto
