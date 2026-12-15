import Proof
import RollSpec

open Recompile.RV64

namespace Alerts.Roll

theorem decode_iff (raw slots : List Nat) :
    decodeSchedule raw = some slots ↔ Canonical raw slots := by
  constructor
  · cases raw with
    | nil => simp [decodeSchedule]
    | cons n body =>
      simp only [decodeSchedule]
      split
      · intro h
        cases h
        assumption
      · simp
  · rintro ⟨pos, bound, small, rfl⟩
    simp [decodeSchedule, Nat.min_eq_left bound, Canonical, pos, bound]
    exact small

/-- No transition reads padding, including after a reset or wrap. -/
theorem transition_byte {raw slots : List Nat} (ok : decodeSchedule raw = some slots)
    (i : Nat) :
    raw[i % slots.length + 1]? = some (prediction slots (i + 1)) ∧
    prediction slots (i + 1) ≤ 2 ∧
    prediction slots (i + slots.length + 1) = prediction slots (i + 1) := by
  obtain ⟨pos, _, small, rfl⟩ := (decode_iff ..).mp ok
  have idx := Nat.mod_lt i pos
  simp only [prediction, Nat.add_mod_right, List.getElem?_cons_succ,
    List.getElem?_append_left idx, List.getElem?_eq_getElem idx, Option.getD_some]
  exact ⟨trivial, small _ (List.getElem_mem ..), trivial⟩

theorem request_byte {raw slots : List Nat} (ok : decodeSchedule raw = some slots)
    (offsets : List Nat) (reset i : Nat) (idx : i < offsets.length) :
    let job := (requests slots offsets reset)[i]'(by simpa [requests] using idx)
    job.1 = offsets[i] ∧ job.2.2 = (i == reset) ∧
    some job.2.1 = (if i = 0 then some 0 else raw[(i - 1) % slots.length + 1]?) := by
  cases i with
  | zero => simp [requests, prediction]
  | succ j => simp [requests, (transition_byte ok j).1]

example : decodeSchedule [1,0,0,0,0] = some [0] := by decide
example : decodeSchedule [4,0,2,0,1] = some [0,2,0,1] := by decide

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

theorem decoded_sweep {raw slots : List Nat} (ok : decodeSchedule raw = some slots)
    (xs : List Reg) (scratch : Nat → Reg) (offsets : List Nat) (reset : Nat) :
    (decodeSchedule raw).bind (fun plan => sweep xs scratch none (requests plan offsets reset)) =
      some (offsets.map fun p => count (frame xs p)) := by
  rw [ok, Option.bind_some, sweep_exact xs scratch _ (seed := none) trivial]
  congr 1
  apply List.ext_getElem <;> simp [requests]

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

theorem resolve_exact (prior : List Nat) (xs : List Reg) (scratch : Nat → Reg)
    (p flips : Nat) (bound : flips ≤ 2) :
    let n := count (frame xs p)
    resolve prior xs scratch p n flips =
      (if flips = 0 then n else n ^^^ 1,
       if flips = 0 then none else some (n, if flips = 2 then n ^^^ 1 else n),
       if flips = 2 then ⟨prior, none, true⟩ else ⟨prior ++ [n], some (p, n), false⟩) := by
  have changed (n : Nat) : n ^^^ 1 ≠ n := by
    intro h
    have := congrArg (fun x => n ^^^ x) h
    simp [← Nat.xor_assoc] at this
  have cases3 : flips = 0 ∨ flips = 1 ∨ flips = 2 := by omega
  rcases cases3 with rfl | rfl | rfl <;> simp [resolve, finish, changed, run_count]

/-- One actual scheduled attempt, including both private low-bit flips.
The first two cases reseed at this offset. The third invalidates the seed. -/
theorem scheduled_recovery (slots offsets prior : List Nat) (reset i : Nat)
    (idx : i < offsets.length) (xs : List Reg) (scratch : Nat → Reg)
    {seed : Seed} (valid : Valid xs seed) (flips : Nat) (bound : flips ≤ 2) :
    let job := (requests slots offsets reset)[i]'(by simpa [requests] using idx)
    let p := offsets[i]
    let correct := count (frame xs p)
    (compute xs scratch job.1 job.2.1 (if job.2.2 then none else seed)).map
      (fun n => (resolve prior xs scratch job.1 n flips).2.2) =
    some (if flips = 2 then ⟨prior, none, true⟩
      else ⟨prior ++ [correct], some (p, correct), false⟩) := by
  have ready : Valid xs (if i == reset then none else seed) := by
    split
    · trivial
    · exact valid
  simp only [requests, List.getElem_mapIdx, compute_exact xs scratch _ _ ready,
    Option.map_some, resolve_exact prior xs scratch _ flips bound]

/-- Recovery consumes precisely the attempted prefix, including the
refusing request. The suffix, every private pass and every seed are observable. -/
theorem drive_exact (xs : List Reg) (scratch : Nat → Reg) (prior : List Nat)
    {seed : Seed} (valid : Valid xs seed) (fault flips : Nat) (jobs : List Request)
    (bound : flips ≤ 2) (target : flips = 2 → fault < jobs.length) :
    drive xs scratch prior seed fault flips jobs =
      some (expectedTrace xs prior seed fault flips jobs) := by
  induction jobs generalizing prior seed fault flips with
  | nil =>
    have h : flips ≠ 2 := by simpa using target
    simp [drive, expectedTrace, expectedEvents, h]
  | cons job rest ih =>
    obtain ⟨p, d, clear⟩ := job
    have ready : Valid xs (if clear then none else seed) := by
      split
      · trivial
      · exact valid
    let n := count (frame xs p)
    have next : Valid xs (some (p, n)) := rfl
    rw [drive, compute_exact xs scratch p d ready]
    cases fault with
    | zero =>
      have tail := ih (prior ++ [n]) next 0 0 (by decide) (by simp)
      simp only [n] at tail
      by_cases failed : flips = 2
      · simp [expectedTrace, expectedEvents, failed, resolve_exact prior xs scratch p 2 (by decide)]
      · simp [resolve_exact prior xs scratch p flips bound, failed, tail, expectedTrace,
          expectedEvents]
    | succ k =>
      have tail := ih (prior ++ [n]) next k flips bound (by simpa using target)
      simp only [n] at tail
      by_cases failed : flips = 2
      · subst flips
        simp [resolve_exact prior xs scratch p 0 (by decide), tail, expectedTrace, expectedEvents]
      · simp [resolve_exact prior xs scratch p 0 (by decide), tail, expectedTrace,
          expectedEvents, failed]

private theorem event_jobs (xs : List Reg) (seed : Seed) (probe : Nat → Nat)
    (jobs : List Request) :
    (expectedEvents xs seed probe jobs).map Attempt.job = jobs := by
  induction jobs generalizing seed probe with
  | nil => rfl
  | cons job rest ih =>
    obtain ⟨p, d, clear⟩ := job
    simp [expectedEvents, ih]

/-- A failed retry consumes the faulting request, publishes only the
earlier frames, and leaves even the reset flags of the tail intact. -/
theorem decoded_refusal {raw slots : List Nat} (ok : decodeSchedule raw = some slots)
    (xs : List Reg) (scratch : Nat → Reg) (offsets : List Nat) (reset fault : Nat)
    (target : fault < offsets.length) :
    let jobs := requests slots offsets reset
    ∃ t : Trace, (decodeSchedule raw).bind (fun plan =>
      drive xs scratch [] none fault 2 (requests plan offsets reset)) = some t ∧
      t.attempts.map Attempt.job = jobs.take (fault+1) ∧
      t.remaining = jobs.drop (fault+1) ∧
      t.state = ⟨(offsets.take fault).map (fun p => count (frame xs p)), none, true⟩ := by
  have idx : fault < (requests slots offsets reset).length := by simpa [requests] using target
  have counts : (requests slots offsets reset).map (fun j => count (frame xs j.1)) =
      offsets.map (fun p => count (frame xs p)) := by
    apply List.ext_getElem <;> simp [requests]
  rw [ok, Option.bind_some, drive_exact xs scratch [] (seed := none) trivial fault 2 _
    (by decide) (fun _ => idx)]
  exact ⟨_, rfl, event_jobs .., rfl, by simp [expectedTrace, counts]⟩

end Alerts.Roll
