import Proof
import Roll

open Recompile.RV64

namespace Alerts.Roll

private theorem append_count (a b : List Reg) : count (a ++ b) = count a + count b := by
  simp [count]

/-- The two slices really share the same samples at the specified offsets.
The departing contribution can be subtracted without unsigned underflow. -/
theorem overlap (xs : List Reg) {q p d : Nat} (h : eligible q p d) :
    let gone := count ((xs.drop q).take d)
    let fresh := count ((xs.drop (q+8)).take d)
    gone ≤ count (frame xs q) ∧
    count (frame xs q) - gone + fresh = count (frame xs p) ∧
    count (frame xs p) ≤ 8 := by
  unfold eligible at h
  have left : frame xs q =
      (xs.drop q).take d ++ (xs.drop p).take (8-d) := by
    rw [frame, ← h.2, ← List.drop_drop, ← List.take_add, show d + (8-d) = 8 by omega]
  have right : frame xs p =
      (xs.drop p).take (8-d) ++ (xs.drop (q+8)).take d := by
    rw [frame, show q+8 = p+(8-d) by omega, ← List.drop_drop, ← List.take_add,
        show 8-d+d = 8 by omega]
  refine ⟨?_, ?_, Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..)⟩
  · rw [left, append_count]
    omega
  · rw [left, right, append_count, append_count]
    omega

theorem compute_exact (xs : List Reg) (scratch : Nat → Reg) (p d : Nat)
    {seed : Seed} (valid : Valid xs seed) :
    compute xs scratch p d seed = some (count (frame xs p)) := by
  cases seed with
  | none => exact run_count ..
  | some entry =>
    obtain ⟨q, n⟩ := entry
    change n = count (frame xs q) at valid
    by_cases h : eligible q p d
    · simp [compute, h, run_count, valid, (overlap xs h).2.1]
    · simp [compute, h, run_count]

theorem sweep_exact (xs : List Reg) (scratch : Nat → Reg) (jobs : List Request)
    {seed : Seed} (valid : Valid xs seed) :
    sweep xs scratch seed jobs = some (jobs.map fun job => count (frame xs job.1)) := by
  induction jobs generalizing seed with
  | nil => rfl
  | cons job rest ih =>
    obtain ⟨p, d, reset⟩ := job
    have ready : Valid xs (if reset then none else seed) := by
      split
      · trivial
      · exact valid
    rw [sweep, compute_exact xs scratch p d ready]
    simp [ih (seed := some (p, count (frame xs p))) rfl]

theorem commit_exact (prior : List Nat) (xs : List Reg) (p : Nat)
    (candidate retry : Option Nat)
    (ok : candidate = some (count (frame xs p)) ∨ retry = some (count (frame xs p))) :
    finish prior xs p candidate retry =
      ⟨prior ++ [count (frame xs p)], some (p, count (frame xs p)), false⟩ ∧
    Valid xs (finish prior xs p candidate retry).seed := by
  by_cases h : candidate = some (count (frame xs p))
  · simp [finish, h, Valid]
  · simp [finish, h, ok.resolve_left h, Valid]

theorem retry_exact (prior : List Nat) (xs : List Reg) (scratch : Nat → Reg)
    (p : Nat) (candidate : Option Nat) :
    finish prior xs p candidate (run Memo.reference scratch 0 (frame xs p)) =
      ⟨prior ++ [count (frame xs p)], some (p, count (frame xs p)), false⟩ := by
  exact (commit_exact _ _ _ _ _ (.inr (run_count ..))).1

theorem terminal (prior : List Nat) (xs : List Reg) (p : Nat)
    {candidate retry : Option Nat} (veto : candidate ≠ some (count (frame xs p)))
    (failed : retry ≠ some (count (frame xs p))) :
    finish prior xs p candidate retry = ⟨prior, none, true⟩ := by
  simp [finish, veto, failed]

end Alerts.Roll
