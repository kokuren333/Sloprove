import AxiomLang.RecompileRV64Adaptive
import AxiomProofs.RecompileRV64

open Recompile Recompile.RV64 Recompile.RV64.Adaptive

namespace AxiomProofs.Recompile.RV64.Adaptive

theorem eligible_iff (q : Request) :
    eligible q = true ↔ q.source = original ∧ q.fuel.toNat = 2 ∧
      q.live = false ∧ q.offer = some (target, 1) := by
  simp [eligible, valid, and_assoc]

private theorem valid_of_eligible {q : Request} (e : eligible q = true) : valid q = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1

theorem reference_eq (q : Request) :
    reference q = if valid q then
      some (word (mask.value q.input.toInt), word 7, 0) else none := by
  unfold reference
  split
  · rename_i h
    simp [valid] at h
    rw [h.1, h.2]
    exact exec_emit mask .pair q.input.toInt (BitVec.le_toInt q.input)
      BitVec.toInt_lt q.scratch 0
  · rfl

theorem counter_bounded (s : State) : s.count ≤ 2 := by cases s <;> simp [State.count]

theorem reject_no_commit (s : State) (q : Request) (h : eligible q = false) :
    (Adaptive.step s q).next = .cold ∧ (Adaptive.step s q).work = .skip ∧
    (Adaptive.step s q).result = reference q := by
  simp [Adaptive.step, prepare, h, State.ready]

theorem veto_fallback (s : State) (q : Request) (h : q.veto = true) :
    (Adaptive.step s q).next = .cold ∧ (Adaptive.step s q).result = reference q ∧
    (Adaptive.step s q).rollback = (prepare s q).next.ready ∧
    (Adaptive.step s q).work = (prepare s q).work := by
  simp [Adaptive.step, h]

theorem check_budget (s : State) (q : Request) (h : q.checkCredit = false) :
    (Adaptive.step s q).work ≠ .check ∧
    ((Adaptive.step s q).next.ready = true → s.ready = true) := by
  cases s <;> cases e : eligible q <;> cases v : q.veto <;>
    simp [Adaptive.step, prepare, e, v, h, State.ready]

/-- On an uninterrupted stream, call two validates and later calls reuse. -/
theorem progress (q : Request) (e : eligible q = true) (v : q.veto = false)
    (c : q.checkCredit = true) :
    (Adaptive.step .cold q).next = .warm ∧
    (Adaptive.step .warm q).next.ready = true ∧ (Adaptive.step .warm q).work = .check ∧
    ∀ s : State, s.ready = true →
      (Adaptive.step s q).next.ready = true ∧ (Adaptive.step s q).work = .reuse := by
  obtain ⟨src,fuel,live,_⟩ := (eligible_iff q).mp e
  have ok : recompile q.source q.live q.fuel.toNat = some (target, 1) := by
    rw [src, live, fuel, original, recompile_emit]
    rfl
  simp [Adaptive.step, prepare, e, v, c, ok, State.ready]
  intro s
  cases s <;> simp

private theorem cached {s : State} (h : s.ready = true) :
    recompile original false 2 = some (target, 1) := by
  cases s with
  | hot ok => exact ok
  | _ => contradiction

/-- Both installation and reuse certify the current bytes and budgets. -/
theorem accept_sound (s : State) (q : Request)
    (h : (Adaptive.step s q).next.ready = true) :
    eligible q = true ∧ q.veto = false ∧
    recompile q.source q.live q.fuel.toNat = some (target, 1) ∧
    (Adaptive.step s q).result = exec target 1 (word q.input.toInt) q.scratch := by
  have e : eligible q = true := by
    cases he : eligible q
    · rw [(reject_no_commit s q he).1] at h
      contradiction
    · rfl
  have v : q.veto = false := by
    cases hv : q.veto
    · rfl
    · rw [(veto_fallback s q hv).1] at h
      contradiction
  refine ⟨e,v,?_,?_⟩
  · obtain ⟨src,fuel,live,_⟩ := (eligible_iff q).mp e
    rw [src, live, fuel]
    exact cached h
  · simp [Adaptive.step, v] at h ⊢
    split at h <;> simp_all

theorem fallback (s : State) (q : Request) (h : (Adaptive.step s q).next.ready = false) :
    (Adaptive.step s q).result = reference q := by
  cases v : q.veto
  · simp [Adaptive.step, v] at h ⊢
    split at h <;> simp_all
  · exact (veto_fallback s q v).2.1

theorem step_sound (s : State) (q : Request) :
    observe q.live (Adaptive.step s q).result = observe q.live (reference q) := by
  cases h : (Adaptive.step s q).next.ready with
  | false => rw [fallback s q h]
  | true =>
    obtain ⟨e,_,ok,result⟩ := accept_sound s q h
    obtain ⟨p,f,k,_,_,_,src,dst,_⟩ := recompile_sound ok
    have lo : -2147483648 ≤ q.input.toInt := BitVec.le_toInt q.input
    have hi : q.input.toInt < 2147483648 := BitVec.toInt_lt
    obtain ⟨_,hs,_⟩ := src q.input.toInt lo hi q.scratch
    obtain ⟨_,ht,_⟩ := dst q.input.toInt lo hi q.scratch
    rw [result, reference, ite_eq_left (valid_of_eligible e), hs, ht]
    simp [observe, ((eligible_iff q).mp e).2.2.1]

/-- Exported bytes reproduce even the unmasked scratch register. -/
theorem block_eq (s : State) (q : Request) :
    (Adaptive.step s q).block.bind (fun b => exec b.1 b.2 (word q.input.toInt) q.scratch) =
      (Adaptive.step s q).result := by
  unfold Report.block
  cases h : (Adaptive.step s q).next.ready with
  | true =>
    rw [(accept_sound s q h).2.2.2]
    cases he : exec target 1 (word q.input.toInt) q.scratch <;> simp [he]
  | false =>
    rw [fallback s q h, reference]
    split
    · rename_i v
      simp [valid] at v
      rw [v.1, v.2]
      cases he : exec original 2 (word q.input.toInt) q.scratch <;> simp [he]
    · rfl

theorem trace_sound (s : State) (qs : List Request) :
    (trace s qs).length = qs.length ∧
    List.zipWith (fun q r => observe q.live r.result) qs (trace s qs) =
      qs.map (fun q => observe q.live (reference q)) := by
  induction qs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨len,eq⟩ := ih (Adaptive.step s q).next
    simp [trace, len, step_sound, eq]

/-- Charge the reference independently. Only a committed single saves a word. -/
theorem accounting (p : Prices) (s : State) (qs : List Request) :
    let rs := trace s qs
    p.total rs + (rs.filter (fun r => r.next.ready)).length * p.wordCost =
      p.baseline qs + p.setup + (rs.map p.overhead).sum := by
  induction qs generalizing s with
  | nil => simp [trace, Prices.total, Prices.baseline]
  | cons q qs ih =>
    specialize ih (Adaptive.step s q).next
    simp only [trace, Prices.total, Prices.baseline, List.map_cons, List.sum_cons,
      List.filter_cons] at ih ⊢
    cases h : (Adaptive.step s q).next.ready with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, fallback s q h]
      omega
    | true =>
      have e := (accept_sound s q h).1
      have v := valid_of_eligible e
      simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul,
        reference_eq q, v, Option.isSome_some]
      omega

theorem break_even (p : Prices) (s : State) (qs : List Request) :
    let rs := trace s qs
    p.total rs < p.baseline qs ↔
      p.setup + (rs.map p.overhead).sum <
        (rs.filter (fun r => r.next.ready)).length * p.wordCost := by
  have := accounting p s qs
  dsimp only at this ⊢
  omega

/-- Even arbitrarily long reuse cannot pay for one extra word per dispatch. -/
theorem no_gain (p : Prices) (s : State) (qs : List Request) (h : p.wordCost ≤ p.dispatch) :
    p.baseline qs ≤ p.total (trace s qs) := by
  apply Nat.le_of_not_gt
  intro gain
  have loss := (break_even p s qs).mp gain
  have bound (rs : List Report) :
      (rs.filter (fun r => r.next.ready)).length * p.wordCost ≤ (rs.map p.overhead).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have charge : p.wordCost ≤ p.overhead r := by unfold Prices.overhead; omega
      cases hr : r.next.ready <;> simp [hr, Nat.add_mul] <;> omega
  have := bound (trace s qs)
  omega

end AxiomProofs.Recompile.RV64.Adaptive
