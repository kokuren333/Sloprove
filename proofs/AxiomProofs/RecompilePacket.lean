import AxiomLang.RecompilePacket
import AxiomProofs.RecompileWindow

/-! Exact ordered decoding and minimum additive payload for a single batch. -/

open Recompile.Review Recompile.Review.Window Recompile.Review.Packet

namespace AxiomProofs.Recompile.Review.Packet

theorem request_spec (msg : List Header) :
    (request msg).Nodup ∧ ∀ h, h ∈ request msg ↔ h ∈ msg := by
  refine ⟨?_, fun _ => List.mem_eraseDups⟩
  unfold request
  cases msg with
  | nil => simp
  | cons h hs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], (request_spec (hs.filter fun b => !b == h)).1⟩
termination_by msg.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem selection (a : Archive) {h : Header} {hs : List Header} (mem : h ∈ hs) :
    detail h (select a hs) = detail h a := by
  induction a with
  | nil => rfl
  | cons e es ih =>
    unfold select at *
    by_cases eq : e.header = h
    · simp [eq, mem, detail]
    · rw [List.filter_cons]
      split <;> simp [detail, eq, ih]

private theorem expand (a : Archive) (msg hs : List Header) (sub : msg ⊆ hs) :
    recover (select a hs) msg = recover a msg := by
  induction msg with
  | nil => rfl
  | cons h msg ih =>
    have tail := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    unfold recover at *
    rw [List.mapM_cons, List.mapM_cons, selection a (sub (List.mem_cons_self ..)), tail]

theorem lookup_eq (a : Archive) (msg : List Header) : lookup a msg = recover a msg :=
  expand a msg _ fun h mem => ((request_spec msg).2 h).mpr mem

theorem review_eq (a batch : Archive) (extra : List Header) :
    review lookup a batch extra = review recover a batch extra := by
  rw [show lookup = recover from funext fun a => funext (lookup_eq a)]

private theorem contains {a : Archive} {h : Header} {e : Event}
    (found : detail h a = some e) : e ∈ a := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    rw [detail] at found
    split at found
    · cases found; simp
    · exact List.mem_cons_of_mem _ (ih found)

private theorem same_detail {a b ys : Archive} {msg : List Header}
    (full : recover a msg = some ys) (other : recover b msg = some ys) :
    ∀ h ∈ msg, detail h a = detail h b := by
  induction msg generalizing ys with
  | nil => simp
  | cons h msg ih =>
    unfold recover at full other
    rw [List.mapM_cons] at full other
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp full
    obtain ⟨xs, hxs, eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp other
    obtain ⟨ys', hys, eq'⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    cases eq'
    intro k hk
    rcases List.mem_cons.mp hk with rfl | mem
    · exact hx.trans hy.symm
    · exact ih hxs hys k mem

/-- Every competing exact reply must contain each selected event, even if
the rival has duplicates, unrelated records or a different order. -/
theorem necessary {a b ys : Archive} {msg : List Header} (ok : Valid a)
    (full : recover a msg = some ys) (other : recover b msg = some ys) :
    packet a msg ⊆ b := by
  intro e mem
  obtain ⟨ha, hh⟩ := List.mem_filter.mp mem
  have req := ((request_spec msg).2 e.header).mp (of_decide_eq_true hh)
  exact contains ((same_detail full other e.header req).symm.trans (detail_exact ok ha))

private theorem charge (w : Event → Nat) {xs ys : Archive}
    (unique : xs.Nodup) (sub : xs ⊆ ys) : cost w xs ≤ cost w ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    have perm := List.perm_cons_erase (sub (List.mem_cons_self ..))
    unfold cost
    rw [(perm.map w).sum_nat, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add_left (ih tail rest) _

theorem minimum {a ys : Archive} {msg : List Header} (ok : Valid a)
    (full : recover a msg = some ys) (w : Event → Nat) :
    recover (packet a msg) msg = some ys ∧
      ∀ b, recover b msg = some ys → cost w (packet a msg) ≤ cost w b := by
  have unique : a.Nodup :=
    List.Pairwise.of_map Event.key (fun _ _ ne eq => ne (congrArg Event.key eq)) ok.1
  exact ⟨(lookup_eq a msg).trans full, fun _ other =>
    charge w (unique.sublist List.filter_sublist) (necessary ok full other)⟩

/-- A cap can block a successful full review exactly when no whole-record
reply fits. No competing payload may change the expected report. -/
theorem bounded_iff {a ys : Archive} (ok : Valid a) (msg : List Header)
    (w : Event → Nat) (cap : Nat) :
    bounded w cap a msg = some ys ↔ recover a msg = some ys ∧
      ∃ b, recover b msg = some ys ∧ cost w b ≤ cap := by
  have eq : recover (packet a msg) msg = recover a msg := lookup_eq a msg
  by_cases fits : cost w (packet a msg) ≤ cap
  · simp [bounded, guard, fits, eq]
    intro full
    exact ⟨_, eq.trans full, fits⟩
  · simp [bounded, guard, fits, failure, Alternative.failure]
    intro full b other
    exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge fits) ((minimum ok full w).2 b other)

/-- Apply the cap to a whole review. Scan failure, missing detail or a
short budget all leave the caller with no report to publish. -/
theorem review_bounded (a batch : Archive) (extra : List Header)
    (w : Event → Nat) (cap : Nat) :
    review (bounded w cap) a batch extra =
      (review recover a batch extra).filter fun r =>
        decide (cost w (packet r.checkpoint (demand r.changes extra)) ≤ cap) := by
  unfold review
  cases scan a batch with
  | none => rfl
  | some b =>
    have same : ∀ msg, recover (packet b msg) msg = recover b msg := lookup_eq b
    by_cases enough : cost w (packet b (demand (delta a b) extra)) ≤ cap <;>
      cases h : recover b (demand (delta a b) extra) <;>
      simp [bounded, guard, Option.filter, same, h, enough, failure, Alternative.failure]

end AxiomProofs.Recompile.Review.Packet
