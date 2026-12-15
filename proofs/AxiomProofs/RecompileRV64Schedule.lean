import AxiomLang.RecompileRV64Schedule
import AxiomProofs.RecompileRV64Adaptive

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Schedule

namespace AxiomProofs.Recompile.RV64.Adaptive.Schedule

theorem stage_iff (c : Control) (p : Policy) (o : Offer) (credit : Bool) :
    (transition c p (.add o credit)).2 = .added ↔ credit = true ∧ o = encode p := by
  cases credit <;> simp [transition]
  split <;> simp_all

theorem enable_iff (c : Control) (p : Policy) (veto : Bool) :
    transition c p (.enable veto) = (⟨p, some p⟩, .enabled) ↔
      veto = false ∧ c.staged = some p := by
  cases veto <;> simp [transition]

theorem fail_closed (c : Control) (p : Policy) (a : Action)
    (h : (transition c p a).2 ∈ [Event.rejected, .exhausted, .rolledBack, .reverted]) :
    (transition c p a).1 = {} := by
  cases a <;> simp [transition] at h ⊢ <;> split at h <;> simp_all
  all_goals split at h <;> simp_all

theorem disable_revert (c : Control) (p : Policy) :
    transition c p .disable = (⟨.equal, c.staged⟩, .disabled) ∧
    transition c p .revert = ({}, .reverted) := ⟨rfl,rfl⟩

theorem update_eq (c : Control) (p : Policy) (o : Offer) (credit veto : Bool) :
    update c p o credit veto =
      if !credit then ({}, [.exhausted])
      else if o ≠ encode p then ({}, [.rejected])
      else if veto then ({}, [.added, .rolledBack])
      else (⟨p, some p⟩, [.added, .enabled]) := by
  cases credit <;> cases veto <;> by_cases h : o = encode p <;>
    simp [update, transition, h]

private theorem fifo (p : Policy) (n : Nat) (s : Slot) (as bs : List Request)
    (h : as.length + bs.length ≤ n) :
    let js := order p n s as bs
    js.length = as.length + bs.length ∧ project false js = as ∧ project true js = bs := by
  induction n generalizing s as bs with
  | zero =>
    simp at h
    simp [h, order, project]
  | succ n ih =>
    cases as with
    | nil =>
      simp at h
      simp [order, List.take_of_length_le h, project, List.filter_map, Function.comp_def]
    | cons a as =>
      cases bs with
      | nil =>
        simp at h
        simp [order, List.take_of_length_le h, project, List.filter_map, Function.comp_def]
      | cons b bs =>
        simp only [List.length_cons] at h
        cases e : turn p s
        · obtain ⟨len,ha,hb⟩ := ih s.next as (b :: bs) (by simp; omega)
          simp [order, e, len, project] at ha hb ⊢
          exact ⟨by omega,ha,hb⟩
        · obtain ⟨len,ha,hb⟩ := ih s.next (a :: as) bs (by simp; omega)
          simp [order, e, len, project] at ha hb ⊢
          exact ⟨by omega,ha,hb⟩

/-- Slots until the next reserved opportunity, including wraparound. -/
def distance (t : Bool) : Slot → Nat
  | .first => if t then 1 else 0
  | .second => if t then 0 else 3
  | .third => if t then 3 else 2
  | .fourth => if t then 2 else 1

private theorem rotation (p : Policy) (s : Slot) (t : Bool) :
    distance t s.next ≤ 3 ∧
    (turn p s ≠ t → distance t s.next + 1 ≤ distance t s) := by
  cases p <;> cases s <;> cases t <;> decide

/-- Every suffix with a pending request for t starts with at most k peer
dispatches. After the first position the common bound is three. -/
def Timely (t : Bool) (k : Nat) : List Job → Prop
  | [] => True
  | j :: js =>
    (project t (j :: js) ≠ [] →
      ((j :: js).takeWhile (fun x => x.1 != t)).length ≤ k) ∧ Timely t 3 js

private theorem single (t u : Bool) (k : Nat) (xs : List Request) :
    Timely t k (xs.map (u, ·)) := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ih 3⟩
    cases t <;> cases u <;>
      simp [project, List.filter_map, Function.comp_def]

private theorem timely_cons (t u : Bool) (q : Request) (js : List Job) (k d : Nat)
    (h : Timely t d js) (hd : d ≤ 3) (step : u ≠ t → d + 1 ≤ k) :
    Timely t k ((u,q) :: js) := by
  cases js with
  | nil => cases t <;> cases u <;> simp [Timely, project]
  | cons j js =>
    rw [Timely] at h
    refine ⟨?_, fun ne => Nat.le_trans (h.1 ne) hd, h.2⟩
    by_cases eq : u = t
    · simp [eq]
    · intro ne
      have hn : project t (j :: js) ≠ [] := by simpa [project, eq] using ne
      have := h.1 hn
      simp [eq]
      have := step eq
      omega

private theorem timely (p : Policy) (n : Nat) (s : Slot) (as bs : List Request)
    (t : Bool) (k : Nat) (hk : distance t s ≤ k) :
    Timely t k (order p n s as bs) := by
  induction n generalizing s as bs k with
  | zero => trivial
  | succ n ih =>
    cases as with
    | nil => exact single _ _ _ _
    | cons a as =>
      cases bs with
      | nil => exact single _ _ _ _
      | cons b bs =>
        obtain ⟨hd,hs⟩ := rotation p s t
        rw [order]
        split <;> rename_i e
        · rw [e] at hs
          exact timely_cons _ _ _ _ _ _ (ih _ _ _ _ (Nat.le_refl _)) hd
            (fun ne => Nat.le_trans (hs ne) hk)
        · have hf := Bool.eq_false_iff.mpr e
          rw [hf] at hs
          exact timely_cons _ _ _ _ _ _ (ih _ _ _ _ (Nat.le_refl _)) hd
            (fun ne => Nat.le_trans (hs ne) hk)

theorem capacity (c : Control) (as bs : List Request) :
    (batch c as bs).isSome = true ↔ as.length + bs.length ≤ 32 := by
  simp [batch]
  omega

theorem service (c : Control) (as bs : List Request) (js : List Job)
    (ok : batch c as bs = some js) :
    js.length = as.length + bs.length ∧ js.length ≤ 32 ∧
    project false js = as ∧ project true js = bs ∧ ∀ t, Timely t 3 js := by
  have bound := (capacity c as bs).mp (by simp [ok])
  unfold batch at ok
  split at ok <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst js
  obtain ⟨len,a,b⟩ := fifo c.running 32 .first as bs bound
  exact ⟨len, len ▸ bound, a, b, fun t => timely _ _ _ _ _ t _ (by cases t <;> decide)⟩

theorem response (c : Control) (as bs : List Request) (o : Offer) (credit veto : Bool)
    (f : Frame) (ok : respond c as bs o credit veto = some f) :
    let p := demand as.length bs.length
    (f.control, f.events) = update c p o credit veto ∧ f.events.length ≤ 2 ∧
    batch f.control as bs = some f.jobs ∧
    (credit = false ∨ veto = true ∨ o ≠ encode p →
      f.control = {} ∧ batch {} as bs = some f.jobs) := by
  let p := demand (as.take 33).length (bs.take 33).length
  let u := update c p o credit veto
  change (batch u.1 as bs).bind (fun js => some (Frame.mk u.1 u.2 js)) = some f at ok
  cases hb : batch u.1 as bs with
  | none => simp [hb] at ok
  | some js =>
    have bound := (capacity _ as bs).mp (by rw [hb]; rfl)
    have hp : p = demand as.length bs.length := by
      simp only [p, List.length_take]
      congr <;> omega
    simp [hb] at ok
    subst f
    dsimp only
    rw [← hp]
    unfold u at hb ⊢
    rw [update_eq] at hb ⊢
    split at hb <;> simp_all
    all_goals split at hb <;> simp_all
    all_goals split at hb <;> simp_all

theorem publication (s : State) (js : List Job) (t : Bool) :
    project t (publish s js) =
      (project t js).map (fun q => observe q.live (reference q)) := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    specialize ih (Recompile.RV64.Adaptive.step s j.2).next
    simp only [publish, project, List.map_cons, trace, List.zipWith_cons_cons,
      step_sound, List.filter_cons] at ih ⊢
    split <;> simp [ih]

theorem count_lt (s : State) (js : List Job) (t : Bool) :
    let qs := project t js
    alerts (project t (publish s js)) =
      if qs.all valid then some (qs.filter (fun q => q.input.toInt < 7)).length
      else none := by
  rw [publication]
  generalize project t js = qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases v : valid q
    · simp [reference_eq, v, observe, alerts]
    · simp [reference_eq, observe, Mask.value_eq, mask] at ih
      by_cases h : q.input.toInt < 7 <;>
        simp [reference_eq, v, observe, Mask.value_eq, mask, h, alerts, ih] <;>
        split <;> simp [Recompile.RV64.word, Nat.add_comm]

theorem switch_bound (prev : Option Bool) (js : List Job) :
    switches prev js ≤ js.length := by
  induction js generalizing prev with
  | nil => exact Nat.le_refl 0
  | cons j js ih =>
    specialize ih (some j.1)
    rw [switches, List.length_cons]
    split <;> omega

private theorem word_bound (rs : List Report) : words rs ≤ 2 * rs.length := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    simp only [words, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have bound : (r.block.map Prod.snd).getD 0 ≤ 2 := by
      cases h : r.result.isSome <;> cases e : r.next.ready <;>
        simp [Report.block, h, e]
    omega

theorem budgets (s : State) (c : Control) (as bs : List Request) (js : List Job)
    (ok : batch c as bs = some js) :
    let rs := trace s (js.map Prod.snd)
    rs.length ≤ 32 ∧ words rs ≤ 64 ∧ switches none js ≤ 32 ∧
      ∀ t n, alerts (project t (publish s js)) = some n → n ≤ 32 := by
  have size := (service c as bs js ok).2.1
  have len := (trace_sound s (js.map Prod.snd)).1
  rw [List.length_map] at len
  have := word_bound (trace s (js.map Prod.snd))
  refine ⟨by omega, by omega, Nat.le_trans (switch_bound _ _) size, ?_⟩
  intro t n hn
  rw [count_lt] at hn
  split at hn
  · cases hn
    apply Nat.le_trans (List.length_filter_le _ _)
    unfold project
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) size
  · contradiction

/-- If an eligible static rotation makes no more task changes on the same
volume, observation and policy changes cannot pay for themselves here. -/
theorem fixed_no_worse (p : Tariff) (obs : Nat) (events : List Event)
    (fixed adaptive : List Job) (volume : fixed.length = adaptive.length)
    (changes : switches none fixed ≤ switches none adaptive) :
    p.scheduler 0 [] fixed ≤ p.scheduler obs events adaptive := by
  have := Nat.mul_le_mul_right p.taskChange changes
  simp [Tariff.scheduler, volume]
  omega

theorem accounting (p : Tariff) (obs : Nat) (events : List Event) (js : List Job) :
    let qs := js.map Prod.snd
    let rs := trace .cold qs
    p.total obs events js + (rs.filter (fun r => r.next.ready)).length * p.calls.wordCost =
      p.calls.baseline qs + p.calls.setup + (rs.map p.calls.overhead).sum +
      p.scheduler obs events js := by
  have := Adaptive.accounting p.calls .cold (js.map Prod.snd)
  dsimp only [Tariff.total] at this ⊢
  omega

end AxiomProofs.Recompile.RV64.Adaptive.Schedule
