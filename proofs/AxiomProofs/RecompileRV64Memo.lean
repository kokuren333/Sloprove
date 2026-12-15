import AxiomLang.RecompileRV64Memo
import AxiomProofs.RecompileRV64Predicate

open Recompile Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.Wasm (Bytes)

namespace AxiomProofs.Recompile.RV64.Predicate

private def expected (q : Request) : Result :=
  some (word (if q.input.toInt < 7 then 1 else 0), 0, 0)

private theorem fresh (s : State) (q : Request) (e : eligible q = true) :
    observe false (Adaptive.step s q).result = expected q := by
  have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1
  have h := Adaptive.step_sound s q
  rw [((Adaptive.eligible_iff q).mp e).2.2.1, Adaptive.reference_eq, ite_eq_left v,
    Mask.value_eq] at h
  exact h

theorem memo_lookup {m : Memo} {q : Request} {bit : Bool} (h : m.lookup q = some bit) :
    eligible q = true ∧ q.veto = false ∧ bit = decide (q.input.toInt < 7) := by
  unfold Memo.lookup at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    refine ⟨ok.1,ok.2,?_⟩
    cases m with
    | empty => contradiction
    | saved key b checked computed =>
      simp only at h
      split at h
      · rename_i same
        obtain ⟨s,x,hx,hn,hb⟩ := computed
        have ready : (Adaptive.step s x).next.ready = true := by rw [hn]; rfl
        have obs := fresh s x (Adaptive.accept_sound s x ready).1
        have eq := congrArg (Option.map resultBit) obs
        have maskBit (r : Result) : (observe false r).map resultBit = r.map resultBit := by
          cases r <;> rfl
        rw [maskBit, hb, Option.some.inj h, expected, hx, ← same] at eq
        by_cases lt : q.input.toInt < 7 <;> simp [lt, resultBit, word] at eq ⊢ <;> exact eq
      · contradiction
  · contradiction

theorem memo_veto (m : Memo) (q : Request) (h : q.veto = true) :
    memoStep m q = (.empty, ⟨observe false (reference q), .pair,
      (prepare m.selector q).work, true⟩) := by
  simp [memoStep, Memo.lookup, h, remember, Adaptive.step, State.ready]

private theorem memo_step (m : Memo) (q : Request) (e : eligible q = true) :
    (memoStep m q).2.result = expected q ∧ (memoStep m q).2.veto = q.veto ∧
    (q.veto = true → (memoStep m q).2.route = .pair) := by
  cases h : m.lookup q with
  | none =>
    simp only [memoStep, h, fresh _ _ e, true_and]
    intro v
    rw [(Adaptive.veto_fallback _ _ v).1]
    rfl
  | some bit =>
    obtain ⟨_,v,rfl⟩ := memo_lookup h
    by_cases lt : q.input.toInt < 7 <;> simp [memoStep, h, v, expected, lt, word]

theorem memo_refused (m : Memo) (b : Bytes) (qs : List Request) :
    memoReplay m b qs = (m, none) ↔ ready b qs = false := by
  cases h : ready b qs <;> simp [memoReplay,h]

private theorem observations (m : Memo) (qs : List Request) (h : qs.all eligible = true) :
    (memoTrace m qs).2.map MemoEvent.result = qs.map expected ∧
    (memoTrace m qs).2.map MemoEvent.veto = qs.map Request.veto ∧
    ∀ e ∈ (memoTrace m qs).2, e.veto = true → e.route = .pair := by
  induction qs generalizing m with
  | nil => simp [memoTrace]
  | cons q qs ih =>
    rw [List.all_cons] at h
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a,b,c⟩ := memo_step m q head
    obtain ⟨x,y,z⟩ := ih (memoStep m q).1 tail
    simp only [memoTrace, List.map_cons, a, b, x, y, true_and,
      List.mem_cons]
    rintro e (rfl | mem) v
    · exact c (b.symm.trans v)
    · exact z e mem v

theorem memo_replay_sound {m : Memo} {b : Bytes} {qs : List Request} {es : List MemoEvent}
    (h : (memoReplay m b qs).2 = some es) :
    b = encode 7 ∧ es.length = qs.length ∧ es.length ≤ 8 ∧
    es.map MemoEvent.result =
      qs.map (fun q => some (word (if q.input.toInt < 7 then 1 else 0), 0, 0)) ∧
    Schedule.alerts (es.map MemoEvent.result) =
      some (qs.filter (fun q => q.input.toInt < 7)).length ∧
    es.map MemoEvent.veto = qs.map Request.veto ∧
    ∀ e ∈ es, e.veto = true → e.route = .pair := by
  cases hr : ready b qs with
  | false => simp [memoReplay, hr] at h
  | true =>
    simp only [memoReplay, hr, ↓reduceIte, Option.some.injEq] at h
    obtain ⟨src,_,limit,_⟩ := (ready_iff b qs).mp hr
    obtain ⟨obs,veto,pair⟩ := observations m qs (Bool.and_eq_true_iff.mp hr).2
    rw [h] at obs veto pair
    have len := congrArg List.length obs
    simp only [List.length_map] at len
    refine ⟨src,len,len ▸ limit,obs,?_,veto,pair⟩
    have base : (Predicate.replay .cold b qs).2 = some (trace .cold qs) := by
      simp [Predicate.replay, hr]
    obtain ⟨_,_,_,_,eq,count⟩ := replay_sound base
    rw [eq] at count
    rw [obs]
    exact count

theorem memo_reference {m : Memo} {b : Bytes} {qs : List Request} {es : List MemoEvent}
    (h : (memoReplay m b qs).2 = some es) :
    es.map MemoEvent.result = qs.map (fun q => observe q.live (reference q)) := by
  rw [(memo_replay_sound h).2.2.2.1]
  have ok : ready b qs = true := by
    cases hr : ready b qs <;> simp [memoReplay,hr] at h ⊢
  apply List.map_congr_left
  intro q mem
  obtain ⟨src,fuel,live,_⟩ := (ready_iff b qs).mp ok |>.2.2.2 q mem
  have v : valid q = true := by simp [valid,src,fuel]
  rw [Adaptive.reference_eq, ite_eq_left v, live, Mask.value_eq]
  rfl

/-- Dropping the entry at any fresh boundary cannot alter refusal or
ordered observations. The replacement run may have different charges. -/
theorem memo_evict (m : Memo) (b : Bytes) (qs : List Request) :
    (memoReplay m b qs).2.map (List.map MemoEvent.result) =
      (memoReplay .empty b qs).2.map (List.map MemoEvent.result) := by
  cases h : ready b qs with
  | false => simp [memoReplay,h]
  | true =>
    have ok := (Bool.and_eq_true_iff.mp h).2
    simp only [memoReplay,h,↓reduceIte,Option.map_some,(observations _ qs ok).1]

theorem memo_credit (m : Memo) (q : Request) (h : q.checkCredit = false) :
    (memoStep m q).2.work ≠ .check := by
  cases eq : m.lookup q <;> simp [memoStep,eq,(Adaptive.check_budget m.selector q h).1]

theorem memo_hit_iff (m : Memo) (q : Request) :
    (memoStep m q).2.route = .hit ↔ eligible q = true ∧ q.veto = false ∧
      ∃ bit checked computed, m = .saved q.input bit checked computed := by
  have hit : (memoStep m q).2.route = .hit ↔ (m.lookup q).isSome = true := by
    cases h : m.lookup q <;> simp [memoStep,h] <;> split <;> simp
  rw [hit]
  cases m with
  | empty => simp [Memo.lookup]
  | saved key bit checked computed =>
    by_cases eq : q.input = key
    · subst key
      have yes : ∃ b c d, Memo.saved q.input bit checked computed = .saved q.input b c d := ⟨bit,checked,computed,rfl⟩
      rw [and_iff_left yes]
      simp [Memo.lookup]
    · simp [Memo.lookup, eq, Ne.symm eq]

private theorem remembered (s : State) (q : Request) (r : Report) (hr : Adaptive.step s q = r)
    (hn : r.next.ready = true) (ho : r.result.isSome = true) :
    ∃ bit checked computed, remember s q r hr = .saved q.input bit checked computed := by
  obtain ⟨next,work,rollback,result⟩ := r
  cases next <;> cases result <;> try contradiction
  rename_i checked value
  exact ⟨resultBit value,checked,⟨s,q,rfl,by rw [hr],by rw [hr]; rfl⟩,rfl⟩

/-- A funded, non-vetoed miss installs exactly the new key. No new
credit is needed to hit it on the next admitted call. -/
theorem memo_fill (m : Memo) (q : Request) (e : eligible q = true)
    (v : q.veto = false) (c : q.checkCredit = true) (miss : m.lookup q = none) :
    (memoStep m q).2.route = .single ∧
    ∀ x, eligible x = true → x.veto = false →
      ((memoStep (memoStep m q).1 x).2.route = .hit ↔ x.input = q.input) := by
  obtain ⟨_,warm,_,hot⟩ := Adaptive.progress q e v c
  have ready : (Adaptive.step m.selector q).next.ready = true := by
    cases m with
    | empty => exact warm
    | saved _ _ checked _ => exact (hot (.hot checked) rfl).1
  have ok : (Adaptive.step m.selector q).result.isSome = true := by
    have obs := fresh m.selector q e
    cases he : (Adaptive.step m.selector q).result <;> simp [he,observe,expected] at obs ⊢
  obtain ⟨bit,k,d,saved⟩ := remembered m.selector q _ rfl ready ok
  constructor
  · simp [memoStep,miss,ready]
  intro x ex vx
  rw [memo_hit_iff, and_iff_right ex, and_iff_right vx]
  simp only [memoStep,miss,saved]
  constructor
  · rintro ⟨_,_,_,eq⟩
    exact (Memo.saved.inj eq).1.symm
  · intro same
    rw [same]
    exact ⟨bit,k,d,rfl⟩

theorem memo_bounds {m : Memo} {b : Bytes} {qs : List Request} {es : List MemoEvent}
    (h : (memoReplay m b qs).2 = some es) :
    (∀ f : MemoEvent → Bool, (es.filter f).length ≤ 8) ∧
    (es.map MemoEvent.words).sum ≤ 16 ∧
    (qs.filter (fun q => q.input.toInt < 7)).length ≤ 8 := by
  obtain ⟨_,len,cap,_⟩ := memo_replay_sound h
  refine ⟨fun f => Nat.le_trans (List.length_filter_le f es) cap, ?_,
    Nat.le_trans (List.length_filter_le _ qs) (len ▸ cap)⟩
  have bound (xs : List MemoEvent) : (xs.map MemoEvent.words).sum ≤ 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      have cost : e.words ≤ 2 := by unfold MemoEvent.words; split <;> decide
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := bound es
  omega

/-- Saved singles must cover all additional work and each extra pair
used without a veto. Both policies pay for the same vetoes. -/
theorem memo_break_even (p : MemoPrices) {m : Memo} {b : Bytes} {qs : List Request}
    {es : List MemoEvent} (h : (memoReplay m b qs).2 = some es) :
    p.total es < p.fixed es ↔
      (es.map p.extra).sum +
        (es.filter (fun e => e.route == .pair && !e.veto)).length * p.wordCost <
      (es.filter (fun e => e.route == .hit)).length * p.wordCost := by
  have hv := (memo_replay_sound h).2.2.2.2.2.2
  have words : (es.map MemoEvent.words).sum + (es.filter (fun e => e.route == .hit)).length =
      es.length + (es.filter (·.veto)).length +
        (es.filter (fun e => e.route == .pair && !e.veto)).length := by
    clear h
    induction es with
    | nil => rfl
    | cons e es ih =>
      specialize ih (fun r hr => hv r (List.mem_cons_of_mem _ hr))
      have v := hv e (by simp)
      cases ev : e.veto <;> cases er : e.route <;>
        simp [MemoEvent.words,ev,er] at v ⊢ <;> omega
  have eq := congrArg (· * p.wordCost) words
  rw [Nat.add_mul, Nat.add_mul] at eq
  unfold MemoPrices.total MemoPrices.fixed
  omega

theorem memo_no_gain (p : MemoPrices) (price : p.wordCost ≤ p.lookup)
    {m : Memo} {b : Bytes} {qs : List Request} {es : List MemoEvent}
    (h : (memoReplay m b qs).2 = some es) : p.fixed es ≤ p.total es := by
  have floor (xs : List MemoEvent) : xs.length * p.wordCost ≤ (xs.map p.extra).sum := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      have charge : p.wordCost ≤ p.extra e := by unfold MemoPrices.extra; omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have bound := Nat.mul_le_mul_right p.wordCost (List.length_filter_le
    (fun e => e.route == .hit) es)
  have := floor es
  apply Nat.le_of_not_gt
  intro gain
  have loss := (memo_break_even p h).mp gain
  omega

end AxiomProofs.Recompile.RV64.Predicate
