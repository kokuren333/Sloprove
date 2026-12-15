import AxiomLang.RecompileRV64Rolling
import AxiomProofs.RecompileRV64Adaptive

open Recompile Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling

namespace AxiomProofs.Recompile.RV64.Adaptive.Rolling

def alert (x : Sample) := decide (x.toInt < 7)
def recount (w : Window) := (w.samples.filter alert).length

def snapshot (w : Window) (s : State) : Cache :=
  ⟨w.stream, w.cursor, w.samples.tail, w.samples.map alert, recount w, s⟩

def Safe (old : Option Cache) : Prop :=
  ∀ c ∈ old, ∃ w s, c = snapshot w s

theorem initial : Safe none := by simp [Safe]

theorem count_le_eight (w : Window) : recount w ≤ 8 := by
  have h := List.length_filter_le alert w.samples
  simpa [Window.samples, w.width, recount] using h

theorem cache_bound (old : Option Cache) (h : Safe old) (c : Cache) (mem : c ∈ old) :
    c.overlap.length = 7 ∧ c.bits.length = 8 ∧ c.count ≤ 8 ∧ c.selector.count ≤ 2 := by
  obtain ⟨w,s,rfl⟩ := h c mem
  refine ⟨?_,?_,count_le_eight w,counter_bounded s⟩ <;>
    simp [snapshot, Window.samples, w.width]

private theorem tally_map (xs : List Sample) :
    tally (xs.map alert) = (xs.filter alert).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : alert x <;> simp [tally, h] at ih ⊢ <;> exact ih

theorem slide_eq_recount (w : Window) (s : State) (x : Sample) :
    slide (snapshot w s) (alert x) =
      ((w.samples.tail ++ [x]).map alert, ((w.samples.tail ++ [x]).filter alert).length) := by
  unfold slide snapshot recount
  cases e : w.samples with
  | nil => simp [Window.samples] at e
  | cons y ys =>
    cases hy : alert y <;> cases hx : alert x <;> simp [hy, hx, Bool.toNat]

theorem hit_iff (m : Mode) (c : Cache) (w : Window) :
    hit m c w = true ↔ m.slides = true ∧ eligible w.last = true ∧
      c.stream = w.stream ∧ c.cursor.toNat + 1 = w.cursor.toNat ∧ c.overlap = w.front := by
  simp [hit, and_assoc]

private theorem call_bit (q : Request) (h : valid q = true) (pair : Bool)
    (s : State) (x : Sample) :
    contribution q.live (step s (call q pair x)) = some (alert x) := by
  have v : valid (call q pair x) = true := h
  change contribution (call q pair x).live _ = _
  unfold contribution
  rw [step_sound, reference_eq, ite_eq_left v]
  by_cases hx : x.toInt < 7 <;>
    simp [call, observe, Mask.value_eq, mask, hx, alert, Recompile.RV64.word]

private theorem scan (q : Request) (h : valid q = true) (pair : Bool)
    (s : State) (xs : List Sample) :
    (trace s (xs.map (call q pair))).mapM (contribution q.live) = some (xs.map alert) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [trace, call_bit q h, ih]

private theorem updated (m : Mode) (old : Option Cache) (h : Safe old) (w : Window) :
    let slot := reuseSlot m old w
    let xs := if slot.isSome then [w.last.input] else w.samples
    update slot (xs.map alert) = some (w.samples.map alert, recount w) := by
  dsimp only
  cases e : reuseSlot m old w with
  | none => simp [update, tally_map, recount]
  | some c =>
    have mem : c ∈ old ∧ hit m c w = true := by
      simpa [reuseSlot, Option.filter_eq_some_iff] using e
    obtain ⟨prev,s,rfl⟩ := h c mem.1
    have overlap : prev.samples.tail = w.front := ((hit_iff ..).mp mem.2).2.2.2.2
    change some (slide (snapshot prev s) (alert w.last.input)) = _
    rw [slide_eq_recount, overlap]
    rfl

theorem staged (m : Mode) (old : Option Cache) (h : Safe old)
    (w : Window) (v : valid w.last = true) :
    ∃ s, (stage m old w).candidate = some (snapshot w s) := by
  let slot := reuseSlot m old w
  let xs := if slot.isSome then [w.last.input] else w.samples
  let rs := trace (seed m old) (xs.map (call w.last (usePair m old slot)))
  have last : ∃ r, rs.getLast? = some r := by
    cases e : rs.getLast? with
    | some r => exact ⟨r,rfl⟩
    | none =>
      have len := (trace_sound (seed m old) (xs.map (call w.last (usePair m old slot)))).1
      rw [List.getLast?_eq_none_iff] at e
      change rs.length = _ at len
      rw [e, List.length_map] at len
      unfold xs at len
      split at len <;> simp [Window.samples] at len
  obtain ⟨r, hr⟩ := last
  have bits : rs.mapM (contribution w.last.live) = some (xs.map alert) :=
    scan _ v _ _ _
  have up : update slot (xs.map alert) = some (w.samples.map alert, recount w) :=
    updated m old h w
  refine ⟨r.next, ?_⟩
  simp only [stage, v, ↓reduceIte]
  simp only [slot, xs, rs] at bits up hr
  simp [bits, up, hr, snapshot]

theorem stage_budget (m : Mode) (old : Option Cache) (w : Window) :
    (stage m old w).reports.length =
      if valid w.last then if (stage m old w).slid then 1 else 8 else 0 := by
  simp only [stage]
  split
  · rw [(trace_sound ..).1, List.length_map]
    split <;> simp [Window.samples, w.width]
  · rfl

theorem veto_preserves_state (old : Option Cache) (d : Draft) :
    (commit old d true).next = old ∧ (commit old d true).published = [] :=
  ⟨rfl,rfl⟩

theorem reject (m : Mode) (old : Option Cache) (w : Window) (v : valid w.last = false) :
    execute m old w = ⟨old, [], [], false, false⟩ := by
  cases e : w.last.veto <;> simp [execute, stage, v, e, commit]

theorem retry_exactly_once (m : Mode) (old : Option Cache) (w : Window)
    (v : valid w.last = true) (late : w.last.veto = true) :
    let o := execute m old w
    o.published = [recount w] ∧ o.recovered = true ∧
    o.reports = (stage m old w).reports ++ (stage .pair none w).reports ∧
    ∃ s, o.next = some (snapshot w s) := by
  obtain ⟨s, hs⟩ := staged .pair none initial w v
  simp [execute, late, v, commit, hs, snapshot]

def output (w : Window) := if valid w.last then [recount w] else []

theorem execute_sound (m : Mode) (old : Option Cache) (h : Safe old) (w : Window) :
    let o := execute m old w
    o.published = output w ∧ Safe o.next := by
  cases v : valid w.last with
  | false => simp [reject m old w v, output, v, h]
  | true =>
    have good (s : State) : Safe (some (snapshot w s)) := by
      intro c hc
      exact ⟨w,s,(Option.mem_some_iff.mp hc).symm⟩
    cases late : w.last.veto with
    | true =>
      obtain ⟨out,_,_,s,next⟩ := retry_exactly_once m old w v late
      simp [out, output, v, next, good]
    | false =>
      obtain ⟨s, hs⟩ := staged m old h w v
      simp [execute, late, commit, hs, output, v, good, show (snapshot w s).count = recount w from rfl]

theorem replay_sound (m : Mode) (old : Option Cache) (h : Safe old) (ws : List Window) :
    (replay m old ws).map Outcome.published = ws.map output := by
  induction ws generalizing old with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨out,next⟩ := execute_sound m old h w
    simp [Recompile.RV64.Adaptive.Rolling.replay, out, ih _ next]

private theorem commit_reports (s : Option Cache) (d : Draft) (b : Bool) :
      (commit s d b).reports = d.reports := by
    cases b <;> cases e : d.candidate <;> simp [commit, e]

theorem budget (m : Mode) (old : Option Cache) (w : Window) :
    (execute m old w).reports.length ≤ 16 := by
  have bound (k : Mode) (s : Option Cache) : (stage k s w).reports.length ≤ 8 := by
    rw [stage_budget]
    split
    · split <;> decide
    · decide
  have first := bound m old
  have second := bound .pair none
  unfold execute
  split <;> simp only [List.length_append, commit_reports] <;> omega

theorem body_budget (m : Mode) (old : Option Cache) (w : Window) :
    Schedule.words (execute m old w).reports ≤ 32 := by
  have bound (rs : List Report) : Schedule.words rs ≤ 2 * rs.length := by
    induction rs with
    | nil => exact Nat.le_refl 0
    | cons r rs ih =>
      simp only [Schedule.words, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [Report.block]
      cases r.result.isSome <;> cases r.next.ready <;> simp <;> omega
  exact Nat.le_trans (bound _) (Nat.mul_le_mul_left 2 (budget m old w))

theorem break_even (p : Tariff) (m n : Mode) (ws : List Window) :
    let a := replay m none ws
    let b := replay n none ws
    p.total m a < p.total n b ↔
      (p.overhead m a : Int) - p.overhead n b <
        ((words b : Int) - words a) * p.calls.wordCost := by
  simp only [Tariff.total, Int.sub_mul, ← Int.natCast_mul]
  omega

/-- All eight recovery calls use the pair, even if the offered bytes are correct. -/
theorem recovery_blocks (w : Window) (v : valid w.last = true) :
    (stage .pair none w).reports.map Report.block = List.replicate 8 (some (original,2)) := by
  have pairs (xs : List Sample) (s : State) :
      (trace s (xs.map (call w.last true))).map Report.block =
        List.replicate xs.length (some (original,2)) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      have e : eligible (call w.last true x) = false := by simp [eligible, call]
      have ok : valid (call w.last true x) = true := v
      obtain ⟨cold,_,eq⟩ := reject_no_commit s _ e
      rw [List.map_cons, trace, List.map_cons, ih, List.length_cons, List.replicate_succ]
      simp [Report.block, eq, cold, reference_eq, ok, State.ready]
  simp only [stage, v, ↓reduceIte]
  change (trace .cold (w.samples.map (call w.last true))).map Report.block = _
  rw [pairs]
  simp [Window.samples, w.width]

def checks (rs : List Report) := (rs.filter fun r => r.work == .check).length

private theorem scan_checks (q : Request) (pair : Bool) (xs : List Sample) (s : State) :
    checks (trace s (xs.map (call q pair))) ≤
      if eligible (call q pair q.input) && q.checkCredit && !s.ready then 1 else 0 := by
  induction xs generalizing s with
  | nil => simp [trace, checks]
  | cons x xs ih =>
    let a := call q pair x
    specialize ih (step s a).next
    rw [List.map_cons, trace]
    change checks (step s a :: trace (step s a).next (xs.map (call q pair))) ≤ _
    simp only [checks, List.filter_cons] at ih ⊢
    have key : eligible (call q pair q.input) = eligible a := rfl
    rw [key] at ih ⊢
    cases e : q.checkCredit with
    | false =>
      have ne := (check_budget s a e).1
      simp [ne, e] at ih ⊢
      exact ih
    | true =>
      cases he : eligible a with
      | false =>
        obtain ⟨_,skipCall,_⟩ := reject_no_commit s a he
        simp [skipCall, he] at ih ⊢
        exact ih
      | true =>
        obtain ⟨warm,hot,check,hitReady⟩ := progress a he rfl e
        cases s with
        | cold =>
          have skipCall : (step .cold a).work = .skip := by
            simp [step, prepare, he, show a.veto = false from rfl, State.ready]
          simp [e, he, skipCall, warm, State.ready] at ih ⊢
          omega
        | warm =>
          rw [hot] at ih
          simp [e, he, check, State.ready] at ih ⊢
          omega
        | hot ok =>
          obtain ⟨ready, reuse⟩ := hitReady (.hot ok) rfl
          rw [ready] at ih
          simp [e, he, reuse, State.ready] at ih ⊢
          exact ih

private theorem stage_checks (m : Mode) (old : Option Cache) (w : Window) :
    checks (stage m old w).reports ≤ if w.last.checkCredit && m != .pair then 1 else 0 := by
  simp only [stage]
  split
  · apply Nat.le_trans (scan_checks ..)
    by_cases eq : m = .pair
    · simp [eq, usePair, call, eligible]
    · cases e : w.last.checkCredit <;> simp [eq] <;> split <;> decide
  · simp [checks]

theorem validation_budget (m : Mode) (old : Option Cache) (w : Window) :
    checks (execute m old w).reports ≤ if w.last.checkCredit then 1 else 0 := by
  have first := stage_checks m old w
  have second := stage_checks .pair none w
  have add (a b : List Report) : checks (a ++ b) = checks a + checks b := by simp [checks]
  have cap : (if m != Mode.pair then 1 else 0) ≤ (1 : Nat) := by split <;> decide
  unfold execute
  split <;> simp only [commit_reports, add] <;>
    cases h : w.last.checkCredit <;> simp only [h, Bool.true_and, Bool.false_and,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at first second ⊢ <;> omega

end AxiomProofs.Recompile.RV64.Adaptive.Rolling
