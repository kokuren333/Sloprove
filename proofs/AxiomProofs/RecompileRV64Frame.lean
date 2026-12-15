import AxiomLang.RecompileRV64Frame
import AxiomProofs.RecompileRV64Predicate

open Recompile Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.Wasm (Bytes)

namespace AxiomProofs.Recompile.RV64.Predicate

theorem feed_append (r : Receiver) (xs ys : Bytes) :
    feed r (xs ++ ys) = feed (feed r xs) ys := by
  induction xs generalizing r with
  | nil => cases r <;> rfl
  | cons b bs ih =>
    cases r with
    | overflow => simp [feed]
    | pending rev fits =>
      simp only [List.cons_append, feed]
      split
      · exact ih _
      · rw [feed]

private theorem feed_pending (rev : Bytes) (fits : rev.length ≤ 9) (xs : Bytes) :
    feed (.pending rev fits) xs =
      if h : (xs.reverse ++ rev).length ≤ 9 then .pending (xs.reverse ++ rev) h
      else .overflow := by
  induction xs generalizing rev with
  | nil => simp [feed, fits]
  | cons b bs ih =>
    rw [feed, List.reverse_cons, List.append_assoc, List.singleton_append]
    split
    · exact ih _ _
    · rw [dite_eq_right (by simp only [List.length_append, List.length_reverse, List.length_cons]; omega)]

theorem feed_bound (r : Receiver) (xs : Bytes) :
    (feed r xs).inspected = min 10 (r.inspected + xs.length) := by
  cases r with
  | overflow => simp [feed, Receiver.inspected]
  | pending rev fits =>
    rw [feed_pending]
    have len : (xs.reverse ++ rev).length = xs.reverse.length + rev.length := List.length_append
    rw [List.length_reverse] at len
    split <;> simp only [Receiver.inspected] <;> omega

theorem overflow_preserves {xs : Bytes} (large : 9 < xs.length)
    (suffix : Bytes) (s : State) (qs : List Request) :
    feed reset xs = .overflow ∧
    finish (feed (feed reset xs) suffix) s qs = (reset, s, none) := by
  have over : feed reset xs = .overflow := by
    unfold reset
    rw [feed_pending, dite_eq_right (by simpa using large)]
  rw [over, feed, finish]
  exact ⟨rfl,rfl⟩

theorem finish_eq (xs : Bytes) (s : State) (qs : List Request) :
    finish (feed reset xs) s qs = (reset, Predicate.replay s xs qs) := by
  unfold reset
  rw [feed_pending]
  split
  · simp [finish, reset]
  · rename_i large
    have hr : ready xs qs = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      have src := ((ready_iff xs qs).mp ok).1
      simp [src, encode] at large
    rw [(refused_preserves s xs qs).mpr hr]
    rfl

theorem finish_iff (xs : Bytes) (s : State) (qs : List Request) :
    (finish (feed reset xs) s qs).2.2.isSome = true ↔
      xs = encode 7 ∧ 0 < qs.length ∧ qs.length ≤ 8 ∧
        ∀ q ∈ qs, q.source = original ∧ q.fuel.toNat = 2 ∧ q.live = false ∧
          q.offer = some (target,1) := by
  rw [finish_eq, ← ready_iff]
  cases h : ready xs qs <;> simp [Predicate.replay, h]

theorem receive_eq (chunks : List Bytes) (r : Receiver) :
    receive r chunks = feed r chunks.flatten := by
  induction chunks generalizing r with
  | nil => cases r <;> rfl
  | cons x xs ih =>
    cases r with
    | overflow => rw [receive, feed]
    | pending => simp [receive, ih, feed_append]

/-- Ten nonempty data events suffice even for an oversized frame. Empty
polls belong to the caller's schedule and cannot be charged as data. -/
theorem receive_limit (r : Receiver) (chunks : List Bytes)
    (data : ∀ x ∈ chunks, 0 < x.length) (n : Nat) (enough : 10 ≤ r.inspected + n) :
    receive r chunks = receive r (chunks.take n) := by
  induction chunks generalizing r n with
  | nil => simp
  | cons x xs ih =>
    cases r with
    | overflow => simp [receive]
    | pending rev fits =>
      cases n with
      | zero =>
        simp only [Receiver.inspected] at enough
        omega
      | succ n =>
        have pos := data x (by simp)
        simp only [List.take_succ_cons, receive]
        apply ih _ (fun b hb => data b (by simp [hb]))
        rw [feed_bound]
        omega

theorem framed_replay_eq (s : State) (chunks : List Bytes) (qs : List Request) :
    framedReplay s chunks qs = (reset, Predicate.replay s chunks.flatten qs) := by
  rw [framedReplay, receive_eq, finish_eq]

theorem framed_refused (s : State) (chunks : List Bytes) (qs : List Request) :
    framedReplay s chunks qs = (reset, s, none) ↔ ready chunks.flatten qs = false := by
  rw [framed_replay_eq, Prod.mk.injEq, eq_self, true_and, refused_preserves]

theorem framed_replay_sound {s : State} {chunks : List Bytes} {qs : List Request}
    {rs : List Report} (h : (framedReplay s chunks qs).2.2 = some rs) :
    chunks.flatten = encode 7 ∧ build chunks.flatten = some mask ∧
    emit mask .pair = original ∧ emit mask .single = target ∧
    recompile (emit mask .pair) false 2 = some (target,1) ∧
    rs = trace s qs ∧ rs.length = qs.length ∧ rs.length ≤ 8 ∧
    rs.map (fun r => observe false r.result) =
      qs.map (fun q => some (word (if q.input.toInt < 7 then 1 else 0), 0, 0)) ∧
    Schedule.alerts (rs.map (fun r => observe false r.result)) =
      some (qs.filter (fun q => q.input.toInt < 7)).length := by
  rw [framed_replay_eq] at h
  obtain ⟨src,rest⟩ := replay_sound h
  have built : build chunks.flatten = some mask := build_iff.mpr ⟨src,rfl⟩
  obtain ⟨pair,single,checked,_⟩ := accepted_recompile built
  exact ⟨src,built,pair,single,checked,rest⟩

/-- Common framing and preflight cancel against a pair subject to the same checks.
Any adaptive-only work beyond Prices is charged separately. -/
theorem framed_break_even (p : Prices) (receive preflight extra : Nat)
    {s : State} {chunks : List Bytes} {qs : List Request} {rs : List Report}
    (h : (framedReplay s chunks qs).2.2 = some rs) :
    receive + preflight + extra + p.total rs < receive + preflight + p.baseline qs ↔
      extra + p.setup + (rs.map p.overhead).sum <
        (rs.filter (fun r => r.next.ready)).length * p.wordCost := by
  rw [framed_replay_eq] at h
  rw [← break_even p extra h]
  omega

end AxiomProofs.Recompile.RV64.Predicate
