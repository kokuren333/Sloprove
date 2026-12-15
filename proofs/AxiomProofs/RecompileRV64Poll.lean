import AxiomLang.RecompileRV64Poll
import AxiomProofs.RecompileRV64Frame

open Recompile Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.Wasm (Bytes)

namespace AxiomProofs.Recompile.RV64.Predicate

theorem polls_append (i : Intake) (xs ys : List Bytes) :
    polls i (xs ++ ys) = polls (polls i xs) ys := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons b bs ih =>
    cases i with
    | expired => simp [polls]
    | collecting => simp only [List.cons_append, polls, ih]

/-- The caller may also submit one event at a time, even after expiry. -/
theorem polls_foldl (i : Intake) (xs : List Bytes) :
    xs.foldl poll i = polls i xs := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    cases i with
    | expired => simp [poll, polls]
    | collecting => rfl

/-- Exact remaining allowance and byte state, including empty events. -/
theorem polls_exact (n : Nat) (bound : n ≤ pollLimit) (r : Receiver) (xs : List Bytes) :
    polls (.collecting n bound r) xs =
      if xs.length ≤ n then
        .collecting (n - xs.length) (Nat.le_trans (Nat.sub_le ..) bound) (receive r xs)
      else .expired (receive r (xs.take n)) := by
  induction xs generalizing n r with
  | nil => cases r <;> simp [polls, receive]
  | cons b bs ih =>
    simp only [polls]
    cases n with
    | zero => cases r <;> simp [poll, polls, receive]
    | succ n =>
      rw [poll, ih]
      simp only [List.length_cons, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub,
        List.take_succ_cons, receive_eq, List.flatten_cons, feed_append]

/-- At most one lookahead event. Never scan the suffix to decide exhaustion. -/
theorem polls_limit (xs : List Bytes) :
    polls beginFrame xs = polls beginFrame (xs.take (pollLimit + 1)) := by
  by_cases h : xs.length ≤ pollLimit + 1
  · rw [List.take_of_length_le h]
  · simp only [beginFrame, polls_exact, List.length_take, List.take_take]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.min_eq_left (by omega)]

theorem polls_inspected (xs : List Bytes) :
    (match polls beginFrame xs with
     | .collecting _ _ r | .expired r => r.inspected) =
      min 10 (xs.take pollLimit).flatten.length := by
  rw [beginFrame, polls_exact]
  by_cases h : xs.length ≤ pollLimit
  · simp [h, List.take_of_length_le h, receive_eq, feed_bound, show reset.inspected = 0 from rfl]
  · simp [h, receive_eq, feed_bound, show reset.inspected = 0 from rfl]

theorem poll_replay_eq (s : State) (xs : List Bytes) (qs : List Request) :
    pollReplay s xs qs =
      (beginFrame, if xs.length ≤ pollLimit then (framedReplay s xs qs).2 else (s, none)) := by
  simp only [pollReplay, beginFrame, polls_exact]
  split <;> rfl

theorem poll_accepted_iff (s : State) (xs : List Bytes) (qs : List Request) :
    (pollReplay s xs qs).2.2.isSome = true ↔
      xs.length ≤ pollLimit ∧ xs.flatten = encode 7 ∧ 0 < qs.length ∧ qs.length ≤ 8 ∧
      ∀ q ∈ qs, q.source = original ∧ q.fuel.toNat = 2 ∧ q.live = false ∧
        q.offer = some (target,1) := by
  rw [poll_replay_eq, framedReplay, receive_eq, ← finish_iff xs.flatten s qs]
  by_cases h : xs.length ≤ pollLimit <;> simp [h]

theorem poll_refused (s : State) (xs : List Bytes) (qs : List Request) :
    pollReplay s xs qs = (beginFrame, s, none) ↔
      pollLimit < xs.length ∨ ready xs.flatten qs = false := by
  rw [poll_replay_eq, framed_replay_eq]
  split
  · rename_i h
    simp [Nat.not_lt.mpr h, refused_preserves]
  · rename_i h
    simp [Nat.lt_of_not_ge h]

/-- No subsequent bytes can rescue an expired frame before retirement. -/
theorem poll_expired (s : State) (xs suffix : List Bytes) (qs : List Request)
    (over : pollLimit < xs.length) :
    retire (polls (polls beginFrame xs) suffix) s qs = (beginFrame, s, none) := by
  rw [← polls_append]
  exact (poll_refused s (xs ++ suffix) qs).mpr (.inl (by simp; omega))

theorem poll_retired (s : State) (xs : List Bytes) (qs next : List Request) :
    let (i, t, _) := pollReplay s xs qs
    retire i t next = (beginFrame, t, none) := by
  have empty (t : State) : pollReplay t [] next = (beginFrame, t, none) := by
    apply (poll_refused ..).mpr
    right
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, ready_iff]
    simp [encode]
  rw [poll_replay_eq]
  exact empty _

theorem poll_replay_sound {s : State} {xs : List Bytes} {qs : List Request}
    {rs : List Report} (h : (pollReplay s xs qs).2.2 = some rs) :
    xs.length ≤ pollLimit ∧ xs.flatten = encode 7 ∧ build xs.flatten = some mask ∧
    emit mask .pair = original ∧ emit mask .single = target ∧
    recompile (emit mask .pair) false 2 = some (target,1) ∧
    rs = trace s qs ∧ rs.length = qs.length ∧ rs.length ≤ 8 ∧
    rs.map (fun r => observe false r.result) =
      qs.map (fun q => some (word (if q.input.toInt < 7 then 1 else 0), 0, 0)) ∧
    Schedule.alerts (rs.map (fun r => observe false r.result)) =
      some (qs.filter (fun q => q.input.toInt < 7)).length := by
  rw [poll_replay_eq] at h
  split at h
  · exact ⟨by assumption, framed_replay_sound h⟩
  · contradiction

/-- Specification only. Length and concatenation here may traverse entire inputs. -/
def expectedFrames (s : State) :
    List (List Bytes × List Request) → State × List (Option (List Report))
  | [] => (s, [])
  | (xs, qs) :: rest =>
    let (t, out) := if xs.length ≤ pollLimit then Predicate.replay s xs.flatten qs else (s, none)
    let (u, outs) := expectedFrames t rest
    (u, out :: outs)

theorem run_frames_exact (s : State) (frames : List (List Bytes × List Request)) :
    runFrames beginFrame s frames = expectedFrames s frames := by
  induction frames generalizing s with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨xs,qs⟩ := f
    rw [runFrames, expectedFrames, ← pollReplay, poll_replay_eq, framed_replay_eq]
    simp only [ih]

theorem poll_break_even (p : Prices) (admission extra : Nat)
    {s : State} {xs : List Bytes} {qs : List Request} {rs : List Report}
    (h : (pollReplay s xs qs).2.2 = some rs) :
    admission + extra + p.total rs < admission + p.baseline qs ↔
      extra + p.setup + (rs.map p.overhead).sum <
        (rs.filter (fun r => r.next.ready)).length * p.wordCost := by
  have ok := (poll_replay_sound h).1
  rw [poll_replay_eq, ite_eq_left ok, framed_replay_eq] at h
  rw [← break_even p extra h]
  omega

end AxiomProofs.Recompile.RV64.Predicate
