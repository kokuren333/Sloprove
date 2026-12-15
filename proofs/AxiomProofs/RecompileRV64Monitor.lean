import AxiomLang.RecompileRV64Monitor
import AxiomProofs.RecompileRV64Predicate

open Recompile Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.RV64.Predicate.Monitor
open Recompile.Wasm (Bytes)

namespace AxiomProofs.Recompile.RV64.Predicate.Monitor

/-- Independent full-stream Boolean intent. -/
def alarm (qs : List Request) : Bool :=
  decide (4 ≤ (qs.filter (fun q => q.input.toInt < 7)).length)

theorem admit_iff (b : Bytes) (qs : List Request) :
    acceptBatch b qs = true ↔ b = encode 7 ∧ qs.length = 8 ∧
      ∀ q ∈ qs, q.source = original ∧ q.fuel.toNat = 2 ∧ q.live = false ∧
        q.offer = some (target,1) := by
  simp [acceptBatch, ready_iff]
  grind

theorem veto_recovery (s : State) (q : Request) (v : q.veto = true) :
    call .adaptive s q = (.cold, reference q, ⟨true, true, (prepare s q).work⟩) := by
  obtain ⟨a,b,_,d⟩ := Adaptive.veto_fallback s q v
  simp [call, a, b, d, v, State.ready]

private theorem call_ok (p : Policy) (s : State) (q : Request) (e : eligible q = true) :
    ∃ t scratch event, call p s q =
      (t, some (word (if q.input.toInt < 7 then 1 else 0), scratch, 0), event) ∧
      event.veto = q.veto ∧ (event.veto = true → event.pair = true) ∧
      (p ≠ .adaptive → event.pair = event.veto ∧ event.work = .skip) := by
  have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1
  have ref := Adaptive.reference_eq q
  rw [ite_eq_left v, Mask.value_eq] at ref
  change reference q = some (word (if q.input.toInt < 7 then 1 else 0), word 7, 0) at ref
  by_cases h : p = .adaptive
  · subst p
    have eq := Adaptive.step_sound s q
    rw [((Adaptive.eligible_iff q).mp e).2.2.1, ref] at eq
    cases r : (Adaptive.step s q).result with
    | none => simp [r, observe] at eq
    | some val =>
      rcases val with ⟨a,t,k⟩
      simp [r, observe] at eq
      refine ⟨(Adaptive.step s q).next, t,
        ⟨q.veto, !(Adaptive.step s q).next.ready, (Adaptive.step s q).work⟩,
        by simp [call, r, eq], rfl, ?_, by simp⟩
      intro veto
      rw [(Adaptive.veto_fallback s q veto).1]
      rfl
  · have single := exec_emit mask .single q.input.toInt (BitVec.le_toInt q.input)
      BitVec.toInt_lt q.scratch 0
    rw [Mask.value_eq] at single
    change exec target 1 _ _ = some (word (if q.input.toInt < 7 then 1 else 0), q.scratch, 0) at single
    refine ⟨s, if q.veto then word 7 else q.scratch, ⟨q.veto,q.veto,.skip⟩,
      ?_, rfl, id, by simp⟩
    cases hv : q.veto <;> simp [call, h, hv, single, ref]

/-- The oracle uses signed inputs and the actual list length, independently
of the executed block and the worker's remaining-sample counter. -/
def visited (short : Bool) (hits : Nat) : List Request → List Bool
  | [] => []
  | q :: qs =>
    if short = true ∧ (4 ≤ hits ∨ hits + (qs.length + 1) < 4) then []
    else q.veto :: visited short (if q.input.toInt < 7 then hits + 1 else hits) qs

private theorem scan_ok (p : Policy) (s : State) (hits : Nat) (qs : List Request)
    (ok : qs.all eligible = true) :
    ∃ a, scan p s hits qs.length qs = some a ∧
      a.alarm = decide (4 ≤ hits + (qs.filter (fun q => q.input.toInt < 7)).length) ∧
      a.events.map Event.veto = visited (decide (p ≠ .full)) hits qs ∧
      ∀ e ∈ a.events, (e.veto = true → e.pair = true) ∧
        (p ≠ .adaptive → e.pair = e.veto ∧ e.work = .skip) := by
  induction qs generalizing s hits with
  | nil => exact ⟨⟨s, decide (4 ≤ hits), []⟩, rfl, rfl, rfl, by simp⟩
  | cons q qs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    by_cases done : p ≠ .full ∧ (4 ≤ hits ∨ hits + (qs.length + 1) < 4)
    · refine ⟨⟨s, decide (4 ≤ hits), []⟩, by simp [scan, done], ?_,
        by simp [visited, done], by simp⟩
      have le := List.length_filter_le (fun z : Request => decide (z.input.toInt < 7)) (q :: qs)
      rw [List.length_cons] at le
      simp only [decide_eq_decide]
      omega
    obtain ⟨t,tmp,e,eq,v,pair,fixed⟩ := call_ok p s q ok.1
    obtain ⟨a,run,bit,path,events⟩ := ih t (if q.input.toInt < 7 then hits + 1 else hits) ok.2
    refine ⟨{a with events := e :: a.events}, ?_, ?_, ?_, ?_⟩
    · by_cases lt : q.input.toInt < 7 <;>
        simp [lt, scan, done, eq, guard, word] at run ⊢ <;> simp [run]
    · rw [bit]
      by_cases lt : q.input.toInt < 7 <;> simp [lt] <;> omega
    · simp [visited, done, v, path]
    · intro event h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨pair, fixed⟩
      · exact events _ h

theorem audit_sound (p : Policy) (s : State) {b : Bytes} {qs : List Request}
    (ok : acceptBatch b qs = true) :
    ∃ a, audit p s b qs = some a ∧ a.alarm = alarm qs ∧
      a.events.map Event.veto = visited (decide (p ≠ .full)) 0 qs ∧
      ∀ e ∈ a.events, (e.veto = true → e.pair = true) ∧
        (p ≠ .adaptive → e.pair = e.veto ∧ e.work = .skip) := by
  have len := ((admit_iff b qs).mp ok).2.1
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  obtain ⟨a,eq,bit,path,events⟩ := scan_ok p s 0 qs all
  rw [len] at eq
  exact ⟨a,by simp [audit, ok, eq], by simpa [alarm] using bit,path,events⟩

/-- Exact public response for every list, including refusal. -/
theorem run_exact (p : Policy) (s : State) (b : Bytes) (qs : List Request) :
    (run p s b qs).2 = if acceptBatch b qs then some (alarm qs) else none := by
  cases ok : acceptBatch b qs with
  | false => simp [run, audit, ok]
  | true =>
    obtain ⟨a,eq,bit,_⟩ := audit_sound p s ok
    simp [run, eq, bit]

/-- The existing exact-count service is an independent replay oracle.
The short path never has to evaluate its discarded inputs. -/
theorem exact_count (p : Policy) (s : State) {b : Bytes} {qs : List Request}
    (ok : acceptBatch b qs = true) :
    ∃ rs n, (Predicate.replay s b qs).2 = some rs ∧
      Schedule.alerts (rs.map (fun r => observe false r.result)) = some n ∧
      (run p s b qs).2 = some (decide (4 ≤ n)) := by
  have ready' := (Bool.and_eq_true_iff.mp ok).2
  have eq : (Predicate.replay s b qs).2 = some (trace s qs) := by
    simp [Predicate.replay, ready']
  obtain ⟨_,_,_,_,_,count⟩ := replay_sound eq
  exact ⟨_,_,eq,count,by simp [run_exact, ok, alarm]⟩

theorem refused (p : Policy) (s : State) (b : Bytes) (qs : List Request) :
    run p s b qs = (s, none) ↔ acceptBatch b qs = false := by
  constructor
  · intro h
    have eq := run_exact p s b qs
    rw [h] at eq
    cases ok : acceptBatch b qs <;> simp_all
  · intro h
    simp [run, audit, h]

theorem visited_prefix (short : Bool) (hits : Nat) (qs : List Request) :
    ∃ tail, qs.map Request.veto = visited short hits qs ++ tail ∧
      (short = false → tail = []) := by
  induction qs generalizing hits with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons q qs ih =>
    rw [visited]
    split
    · rename_i stop
      exact ⟨_,rfl,by simp [stop.1]⟩
    · obtain ⟨tail,eq,full⟩ := ih (if q.input.toInt < 7 then hits + 1 else hits)
      exact ⟨tail, by simp [eq], full⟩

private theorem visited_lower (hits : Nat) (qs : List Request)
    (bound : hits ≤ 8 - qs.length) (cap : qs.length ≤ 8) :
    qs.length ≤ (visited true hits qs).length + 4 := by
  induction qs generalizing hits with
  | nil => simp
  | cons q qs ih =>
    rw [List.length_cons] at bound cap
    rw [visited, List.length_cons]
    split
    · simp only [List.length_nil]
      omega
    · rw [List.length_cons]
      specialize ih (if q.input.toInt < 7 then hits + 1 else hits) (by split <;> omega) (by omega)
      omega

theorem bounds {p : Policy} {s : State} {b : Bytes} {qs : List Request} {a : Audit}
    (h : audit p s b qs = some a) :
    4 ≤ a.events.length ∧ a.events.length ≤ 8 ∧ probes p a.events.length ≤ 8 ∧
      (a.events.map Event.words).sum ≤ 16 ∧ a.next.count ≤ 2 := by
  have ok : acceptBatch b qs = true := by
    cases ha : acceptBatch b qs <;> simp [audit, ha] at h ⊢
  obtain ⟨a',eq,_,path,_⟩ := audit_sound p s ok
  obtain rfl := Option.some.inj (eq.symm.trans h)
  have n := ((admit_iff b qs).mp ok).2.1
  obtain ⟨tail,pre,full⟩ := visited_prefix (decide (p ≠ .full)) 0 qs
  rw [← path] at pre
  have le := congrArg List.length pre
  simp only [List.length_map, List.length_append, n] at le
  have upper : a'.events.length ≤ 8 := by omega
  refine ⟨?_, upper, by simp [probes]; split <;> omega, ?_, Adaptive.counter_bounded _⟩
  · by_cases f : p = .full
    · rw [full (by simp [f]), List.length_nil] at le
      omega
    · have low := visited_lower 0 qs (by omega) (by omega)
      simp only [f, ne_eq, not_false_eq_true, decide_true] at path
      rw [← path, List.length_map, n] at low
      omega
  · suffices ∀ es : List Event, (es.map Event.words).sum ≤ 2 * es.length by
      have := this a'.events
      omega
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, Event.words, List.length_cons]
      split <;> omega

/-- The same batch attains the upper bound for all three policies,
even with an already hot selector. -/
theorem worst_calls (p : Policy) (s : State) :
    ∃ a, audit p s (encode 7) ([7,7,7,7,6,6,6,6].map fixture) = some a ∧
      a.events.length = 8 := by
  have ok : acceptBatch (encode 7) ([7,7,7,7,6,6,6,6].map fixture) = true := by
    rw [admit_iff]
    simp [fixture]
  obtain ⟨a,eq,_,path,_⟩ := audit_sound p s ok
  refine ⟨a,eq,?_⟩
  rw [← List.length_map (f := Event.veto), path]
  cases p <;> rfl

theorem priced (t : Tariff) {p : Policy} {s : State} {b : Bytes}
    {qs : List Request} {a : Audit} (h : audit p s b qs = some a) :
    a.events.map Event.veto = visited (decide (p ≠ .full)) 0 qs ∧
    (p ≠ .adaptive → t.premium p a.events = 0) ∧
    (a.events.map Event.words).sum = a.events.length + (a.events.map Event.veto).count true +
      (a.events.filter (fun e => e.pair && !e.veto)).length := by
  have ok : acceptBatch b qs = true := by
    cases ha : acceptBatch b qs <;> simp [audit, ha] at h ⊢
  obtain ⟨a',eq,_,path,events⟩ := audit_sound p s ok
  obtain rfl := Option.some.inj (eq.symm.trans h)
  refine ⟨path, ?_, ?_⟩
  · intro f
    have zero : ∀ e ∈ a'.events, t.extra e = 0 := by
      intro e mem
      obtain ⟨pair,work⟩ := (events e mem).2 f
      simp [Tariff.extra, pair, work]
    simp [Tariff.premium, f, List.map_congr_left zero]
    generalize a'.events = es
    induction es <;> simp_all
  · clear path eq
    generalize a'.events = es at events ⊢
    induction es with
    | nil => simp
    | cons e es ih =>
      have pair := (events e (by simp)).1
      specialize ih (fun x hx => events x (List.mem_cons_of_mem _ hx))
      cases hv : e.veto <;> cases hp : e.pair <;>
        simp [Event.words, hv, hp] at pair ⊢ <;> omega

/-- The adaptive selector visits exactly the fixed early prefix. No
nonnegative tariff can make it strictly cheaper under this contract. -/
theorem fixed_floor (t : Tariff) {s u : State} {b : Bytes} {qs : List Request} {a f : Audit}
    (ha : audit .adaptive s b qs = some a) (hf : audit .early u b qs = some f) :
    a.events.map Event.veto = f.events.map Event.veto ∧
    t.total .adaptive a.events = t.total .early f.events + t.premium .adaptive a.events ∧
    t.total .early f.events ≤ t.total .adaptive a.events := by
  obtain ⟨path,_,_⟩ := priced t ha
  obtain ⟨fixed,zero,_⟩ := priced t hf
  have same := path.trans fixed.symm
  have len := congrArg List.length same
  simp only [List.length_map] at len
  refine ⟨same, ?_⟩
  simp [Tariff.total, same, len, zero (by decide), probes]

/-- A skipped veto also saves the second word and the recovery charge.
Admission and one publication are common to both successful policies. -/
theorem break_even (t : Tariff) {p : Policy} {s u : State} {b : Bytes}
    {qs : List Request} {a f : Audit} (ha : audit p s b qs = some a)
    (hf : audit .full u b qs = some f) :
    ∃ skipped, f.events.map Event.veto = a.events.map Event.veto ++ skipped ∧
      (t.total p a.events < t.total .full f.events ↔
        probes p a.events.length * t.stop + t.premium p a.events <
          skipped.length * (t.dispatch + t.wordCost) +
          skipped.count true * (t.recovery + t.wordCost)) := by
  obtain ⟨path,_,_⟩ := priced t ha
  obtain ⟨fixed,zero,_⟩ := priced t hf
  obtain ⟨suffix,pre,_⟩ := visited_prefix (decide (p ≠ .full)) 0 qs
  obtain ⟨tail,all,empty⟩ := visited_prefix false 0 qs
  rw [empty rfl, List.append_nil] at all
  rw [← path] at pre
  have same := fixed.trans (all.symm.trans pre)
  refine ⟨suffix,same,?_⟩
  have no : probes .full f.events.length = 0 := rfl
  unfold Tariff.total
  rw [same, zero (by decide), no, Tariff.base, Tariff.base, List.length_append,
    List.count_append, Nat.add_mul, Nat.add_mul, Nat.zero_mul]
  omega

end AxiomProofs.Recompile.RV64.Predicate.Monitor
