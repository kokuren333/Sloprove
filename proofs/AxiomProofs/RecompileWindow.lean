import AxiomLang.RecompileWindow
import AxiomProofs.RecompileReplay

/-! Exact capacity for avoiding a full replay, measured in suffix records. -/

open Recompile.Review Recompile.Review.Window

namespace AxiomProofs.Recompile.Review.Window

theorem recent_bound (slots : Nat) (a : Archive) :
    (recent slots a).length = min slots a.length := by
  rw [recent, List.length_drop]
  omega

theorem need_le (msg : List Header) (a : Archive) : need msg a ≤ a.length := by
  induction a with
  | nil => exact Nat.le_refl 0
  | cons e es ih => rw [need, List.length_cons]; split <;> omega

private theorem detail_mem {a : Archive} {h : Header} {e : Event}
    (hit : detail h a = some e) : e ∈ a := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    rw [detail] at hit
    split at hit
    · cases hit; simp
    · exact List.mem_cons_of_mem _ (ih hit)

private theorem recover_sub {a ys : Archive} {msg : List Header}
    (hit : recover a msg = some ys) : ∀ e ∈ ys, e ∈ a := by
  induction msg generalizing ys with
  | nil =>
    change some [] = some ys at hit
    cases hit
    simp
  | cons h msg ih =>
    unfold recover at hit
    rw [List.mapM_cons] at hit
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨xs, hs, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · exact detail_mem hx
    · exact ih hs _ mem

private theorem skip {e : Event} {es : Archive} {msg : List Header}
    (miss : e.header ∉ msg) : recover (e :: es) msg = recover es msg := by
  induction msg with
  | nil => rfl
  | cons h msg ih =>
    simp only [List.mem_cons, not_or] at miss
    unfold recover at *
    rw [List.mapM_cons, List.mapM_cons, detail, ite_eq_right miss.1, ih miss.2]

/-- Exact ordered response, including repeated requests. A dropped requested
record cannot be replaced by a later edit, even with the same synthetic head. -/
theorem recent_iff {a ys : Archive} (ok : Valid a) (msg : List Header) (slots : Nat) :
    recover (recent slots a) msg = some ys ↔
      recover a msg = some ys ∧ need msg a ≤ slots := by
  induction a with
  | nil => simp [recent, need]
  | cons e es ih =>
    by_cases fits : (e :: es).length ≤ slots
    · have enough := Nat.le_trans (need_le msg _) fits
      rw [recent, Nat.sub_eq_zero_of_le fits, List.drop_zero, and_iff_left enough]
    have tail : recent slots (e :: es) = recent slots es := by
      unfold recent
      rw [List.length_cons, show es.length + 1 - slots = es.length - slots + 1 by
        simp only [List.length_cons] at fits
        omega, List.drop_succ_cons]
    rw [tail, need]
    split
    next requested =>
      have short : ¬ es.length + 1 ≤ slots := fits
      simp only [short, and_false, iff_false]
      intro hit
      rw [recover_unique hit] at requested
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp requested
      apply (List.nodup_cons.mp ok.1).1
      exact List.mem_map.mpr ⟨x, List.mem_of_mem_drop (recover_sub hit x hx),
        congrArg Header.key eq⟩
    next absent =>
      rw [skip absent]
      exact ih ⟨(List.nodup_cons.mp ok.1).2, fun x hx => ok.2 x (List.mem_cons_of_mem _ hx)⟩

theorem minimum {a ys : Archive} {msg : List Header} (ok : Valid a)
    (available : recover a msg = some ys) :
    recover (recent (need msg a) a) msg = some ys ∧
    ∀ slots, recover (recent slots a) msg = some ys → need msg a ≤ slots :=
  ⟨(recent_iff ok _ _).mpr ⟨available, Nat.le_refl _⟩,
    fun _ hit => ((recent_iff ok _ _).mp hit).2⟩

theorem fetch_eq {a : Archive} (ok : Valid a) (slots : Nat) (msg : List Header) :
    fetch slots a msg = recover a msg := by
  unfold fetch
  split
  next hit => exact ((recent_iff ok _ _).mp hit).1.symm
  next => rfl

/-- Whole reports agree, so every subsequent pure check of recovered bytes,
fuel, headers and context agrees too. Includes conflicts and absent detail. -/
theorem review_eq {a : Archive} (ok : Valid a) (slots : Nat) (batch : Archive)
    (extra : List Header) :
    review (fetch slots) a batch extra = review recover a batch extra := by
  unfold review
  cases h : scan a batch with
  | none => rfl
  | some b =>
    simp [fetch_eq (scan_spec ok h).1]

theorem rollback {a batch b : Archive} (ok : Valid a) (slots : Nat)
    {extra : List Header} (done : scan a batch = some b)
    (missing : recover b (demand (delta a b) extra) = none) :
    review (fetch slots) a batch extra = none ∧
      publish a (review (fetch slots) a batch extra) = a := by
  rw [review_eq ok]
  simp [review, done, missing, publish]

/-- Re-submit the retained batch together with late arrivals. When all
requests can now be filled, both deltas appear once, in order. -/
theorem retry {a batch b late d ys : Archive} (ok : Valid a) (slots : Nat)
    {extra : List Header} (first : scan a batch = some b)
    (missing : recover b (demand (delta a b) extra) = none)
    (second : scan b late = some d)
    (ready : recover d (demand (delta a b ++ delta b d) extra) = some ys) :
    let prior := publish a (review (fetch slots) a batch extra)
    review (fetch slots) prior (batch ++ late) extra =
      some ⟨d, delta a b ++ delta b d, ys⟩ := by
  dsimp only
  rw [(rollback ok slots first missing).2, review_eq ok]
  simp [review, scan_append, first, second, delta_append ok first second, ready]

end AxiomProofs.Recompile.Review.Window
