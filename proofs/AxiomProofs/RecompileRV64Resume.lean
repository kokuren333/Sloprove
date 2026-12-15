import AxiomLang.RecompileRV64Resume
import AxiomProofs.RecompileRV64Schedule

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Schedule
open Recompile.RV64.Adaptive.Schedule.Resume

namespace AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume

def Bounded (s : Machine) : Prop :=
  s.a.length + s.b.length ≤ 32 ∧ s.calls ≤ 32 ∧ s.checks ≤ 32 ∧
  (∀ q ∈ s.a, fits q = true) ∧ (∀ q ∈ s.b, fits q = true)

theorem initial (p : Policy) : Bounded { control := { running := p } } := by
  simp [Bounded]

theorem payload (q : Request) : fits q = true ↔
    q.source.length ≤ 8 ∧ ∀ o ∈ q.offer, o.1.length ≤ 4 := by
  cases h : q.offer <;> simp [fits, h] <;> omega

theorem suspended (s : Machine) (h : s.calls = 0) :
    advance s .poll = (s, .suspended) := by simp [advance, poll, h]

theorem admission (s : Machine) (j : Job) :
    (advance s (.arrive j)).2.arrivals = [j] ↔
      s.a.length + s.b.length < 32 ∧ fits j.2 = true := by
  cases h : j.1 <;> simp [advance, h] <;> split <;> simp_all [Receipt.arrivals]

theorem funding (s : Machine) (c : Command) (n k : Nat) :
    (advance s c).2 = .funded n k ↔ ∃ a b : UInt8,
      c = .grant a b ∧ s.calls + a.toNat ≤ 32 ∧ s.checks + b.toNat ≤ 32 ∧
      a.toNat = n ∧ b.toNat = k := by
  cases c with
  | grant a b => simp [advance]; split <;> grind
  | configure => simp [advance]
  | arrive => simp [advance]; split <;> simp
  | poll =>
    simp [advance, poll]
    split
    · simp
    · split <;> simp [serve]
      split <;> simp

private def expected (j : Job) := (j.1, observe j.2.live (reference j.2))

private structure One (s : Machine) (t : Bool) (u : Machine) (r : Receipt) : Prop where
  bound : Bounded u
  fifo : project t r.jobs ++ u.queue t = s.queue t ++ project t r.arrivals
  calls : u.calls + r.jobs.length = s.calls + r.grantCalls
  checks : u.checks + r.spent = s.checks + r.grantChecks
  wait : s.queue t ≠ [] → project t r.jobs = [] →
    r.jobs.length + distance t u.slot ≤ distance t s.slot
  outputs : r.outputs = r.jobs.map expected
  selector : ∀ qs, trace s.selector (r.issued ++ qs) = r.reports ++ trace u.selector qs

private theorem charge (s : Machine) (q : Request) :
    debit (step s.selector (issue q (decide (0 < s.checks)))).work ≤ s.checks := by
  by_cases h : s.checks = 0
  · have no := check_budget s.selector (issue q false) (by simp [issue])
    simp [h, debit, no.1]
  · unfold debit
    split <;> omega

private theorem reserved (s : Slot) (p : Policy) (t : Bool) (h : turn p s ≠ t) :
    1 + distance t s.next ≤ distance t s := by
  cases p <;> cases s <;> cases t <;> revert h <;> decide

private theorem served (s : Machine) (t : Bool) (j : Job) (as bs : List Request)
    (hs : Bounded s) (hc : s.calls ≠ 0)
    (ha : s.a = (if j.1 then [] else [j.2]) ++ as)
    (hb : s.b = (if j.1 then [j.2] else []) ++ bs)
    (ht : s.queue t ≠ [] → j.1 ≠ t → turn s.control.running s.slot ≠ t) :
    One s t (serve s j as bs).1 (serve s j as bs).2 := by
  have budget := charge s j.2
  have obs := step_sound s.selector (issue j.2 (decide (0 < s.checks)))
  simp only [serve]
  constructor
  · simp only [Bounded, ha, hb] at hs ⊢
    cases h : j.1 <;> simp [h] at hs ⊢ <;> exact ⟨by omega, by omega, by omega, by grind⟩
  · cases h : j.1 <;> cases t <;>
      simp [Machine.queue, Receipt.jobs, Receipt.arrivals, project, ha, hb, h]
  · simp [Receipt.jobs, Receipt.grantCalls]; omega
  · simp only [Receipt.spent, Receipt.grantChecks, Nat.add_zero]
    exact Nat.sub_add_cancel budget
  · intro pending miss
    apply reserved _ s.control.running
    apply ht pending
    simpa [project, Receipt.jobs] using miss
  · simp only [Receipt.outputs, Receipt.jobs, List.map_cons, List.map_nil, expected]
    rw [show observe j.2.live (step s.selector (issue j.2 (decide (0 < s.checks)))).result =
      observe j.2.live (reference j.2) from obs]
  · intro qs
    rfl

private theorem polled (s : Machine) (t : Bool) (hs : Bounded s) :
    One s t (poll s).1 (poll s).2 := by
  unfold poll
  split
  · exact ⟨hs, by simp [Receipt.jobs, Receipt.arrivals, project], rfl, rfl,
      by simp [Receipt.jobs], rfl, fun _ => rfl⟩
  rename_i hc
  cases ha : s.a <;> cases hb : s.b
  · exact ⟨hs, by simp [Receipt.jobs, Receipt.arrivals, project], rfl, rfl,
      by simp [Receipt.jobs], rfl, fun _ => rfl⟩
  · apply served _ _ _ _ _ hs hc ha hb
    cases t <;> simp [Machine.queue, ha]
  · apply served _ _ _ _ _ hs hc ha hb
    cases t <;> simp [Machine.queue, hb]
  · simp only
    split <;> rename_i h
    · apply served _ _ _ _ _ hs hc ha hb
      simp [h]
    · apply served _ _ _ _ _ hs hc ha hb
      simp [Bool.eq_false_iff.mpr h]

private theorem one (s : Machine) (t : Bool) (c : Command) (hs : Bounded s) :
    One s t (advance s c).1 (advance s c).2 := by
  have noop : One s t s .refused :=
    ⟨hs, by simp [Receipt.jobs, Receipt.arrivals, project], rfl, rfl,
      by simp [Receipt.jobs], rfl, fun _ => rfl⟩
  cases c with
  | poll => exact polled _ _ hs
  | arrive j =>
    rw [advance]
    split
    · rename_i ok
      simp at ok
      cases h : j.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        refine ⟨?_, ?_, rfl, rfl, by simp [Receipt.jobs], rfl, fun _ => rfl⟩
      · simp [Bounded] at hs ⊢; grind
      · cases t <;> simp [Receipt.jobs, Receipt.arrivals, project, Machine.queue, h]
      · simp [Bounded] at hs ⊢; grind
      · cases t <;> simp [Receipt.jobs, Receipt.arrivals, project, Machine.queue, h]
    · exact noop
  | grant n k =>
    rw [advance]
    split
    · refine ⟨?_, by simp [Receipt.jobs, Receipt.arrivals, project, Machine.queue],
        rfl, rfl, by simp [Receipt.jobs], rfl, fun _ => rfl⟩
      simp only [Bounded] at hs ⊢
      grind
    · exact noop
  | configure o v =>
    simp only [advance]
    refine ⟨?_, by simp [Receipt.jobs, Receipt.arrivals, project, Machine.queue],
      rfl, ?_, by simp [Receipt.jobs], rfl, fun _ => rfl⟩
    · exact ⟨hs.1, hs.2.1, by have := hs.2.2.1; dsimp; omega, hs.2.2.2⟩
    · rw [update_eq]
      by_cases h : s.checks = 0
      · simp [h, Receipt.spent, Receipt.grantChecks]
      · have pos : 0 < s.checks := by omega
        simp [pos, Receipt.grantChecks]
        split
        · split <;> simp [Receipt.spent] <;> omega
        · simp [Receipt.spent]; omega

private theorem project_append (t : Bool) (xs ys : List Job) :
    project t (xs ++ ys) = project t xs ++ project t ys := by
  simp [project]

/-- A history can stop at any boundary, including with positive balances
and pending requests. No assumption that the caller keeps polling. -/
private structure History (s : Machine) (t : Bool) (u : Machine) (rs : List Receipt) : Prop where
  bound : Bounded u
  fifo : project t (rs.flatMap Receipt.jobs) ++ u.queue t =
    s.queue t ++ project t (rs.flatMap Receipt.arrivals)
  calls : u.calls + (rs.flatMap Receipt.jobs).length = s.calls + (rs.map Receipt.grantCalls).sum
  checks : u.checks + (rs.map Receipt.spent).sum = s.checks + (rs.map Receipt.grantChecks).sum
  wait : s.queue t ≠ [] → project t (rs.flatMap Receipt.jobs) = [] →
    (rs.flatMap Receipt.jobs).length + distance t u.slot ≤ distance t s.slot
  outputs : rs.flatMap Receipt.outputs = (rs.flatMap Receipt.jobs).map expected
  selector : rs.flatMap Receipt.reports = trace s.selector (rs.flatMap Receipt.issued)

private theorem history (s : Machine) (t : Bool) (cs : List Command) (hs : Bounded s) :
    History s t (replay s cs).1 (replay s cs).2 := by
  induction cs generalizing s with
  | nil =>
    exact ⟨hs, by simp [replay, project], rfl, rfl, by simp [replay], rfl, rfl⟩
  | cons c cs ih =>
    let m := (advance s c).1
    let r := (advance s c).2
    let u := (replay m cs).1
    let rs := (replay m cs).2
    have a : One s t m r := one _ _ c hs
    have b : History m t u rs := ih m a.bound
    change History s t u (r :: rs)
    constructor
    · exact b.bound
    · simp only [List.flatMap_cons, project_append, List.append_assoc, b.fifo]
      rw [← List.append_assoc, a.fifo, List.append_assoc]
    · have := a.calls
      have := b.calls
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      omega
    · have := a.checks
      have := b.checks
      simp only [List.map_cons, List.sum_cons]
      omega
    · simp only [List.flatMap_cons, project_append, List.append_eq_nil_iff, List.length_append]
      rintro pending ⟨miss,rest⟩
      have still : m.queue t ≠ [] := by
        have h := a.fifo
        rw [miss, List.nil_append] at h
        simp [h, pending]
      have := a.wait pending miss
      have := b.wait still rest
      omega
    · simp only [List.flatMap_cons, List.map_append, a.outputs, b.outputs]
    · simp only [List.flatMap_cons, a.selector, b.selector]

theorem conservation (s : Machine) (cs : List Command) (hs : Bounded s) :
    let (u,rs) := replay s cs
    Bounded u ∧
    u.calls + (rs.flatMap Receipt.jobs).length = s.calls + (rs.map Receipt.grantCalls).sum ∧
    u.checks + (rs.map Receipt.spent).sum = s.checks + (rs.map Receipt.grantChecks).sum := by
  have h := history s false cs hs
  exact ⟨h.bound, h.calls, h.checks⟩

/-- For each accepted occurrence, its position is either in the completed
prefix or the remaining FIFO. This also covers equal adjacent requests. -/
theorem exactly_once (s : Machine) (cs : List Command) (t : Bool) (hs : Bounded s) :
    let (u,rs) := replay s cs
    project t (rs.flatMap Receipt.jobs) ++ u.queue t =
      s.queue t ++ project t (rs.flatMap Receipt.arrivals) ∧
    rs.flatMap Receipt.outputs = publish s.selector (rs.flatMap Receipt.jobs) := by
  have h := history s t cs hs
  refine ⟨h.fifo, h.outputs.trans ?_⟩
  suffices ∀ (js : List Job) (z : State), js.map expected = publish z js from this _ _
  intro js
  induction js with
  | nil => intro z; rfl
  | cons j js ih =>
    intro z
    rw [List.map_cons, ih (step z j.2).next]
    simp only [expected, publish, List.map_cons, trace, List.zipWith_cons_cons, step_sound]

theorem signed_count (s : Machine) (cs : List Command) (t : Bool) (hs : Bounded s) :
    let rs := (replay s cs).2
    let qs := project t (rs.flatMap Receipt.jobs)
    alerts (project t (rs.flatMap Receipt.outputs)) =
      if qs.all valid then some (qs.filter (fun q => q.input.toInt < 7)).length else none := by
  dsimp only
  rw [(exactly_once s cs t hs).2]
  exact count_lt _ _ _

/-- Apply to any interval starting with a pending head and ending before
its service. Grants, policy changes and stalls cannot extend the bound. -/
theorem peer_bound (s : Machine) (cs : List Command) (t : Bool) (hs : Bounded s)
    (pending : s.queue t ≠ []) (miss : project t ((replay s cs).2.flatMap Receipt.jobs) = []) :
    ((replay s cs).2.flatMap Receipt.jobs).length + distance t (replay s cs).1.slot ≤
      distance t s.slot ∧ distance t s.slot ≤ 3 := by
  exact ⟨(history s t cs hs).wait pending miss, by cases t <;> cases s.slot <;> decide⟩

theorem work_conserving (s : Machine) :
    (advance s .poll).2.jobs.length = if s.calls = 0 ∨ s.drained then 0 else 1 := by
  by_cases h : s.calls = 0
  · simp [suspended s h, Receipt.jobs, h]
  · cases ha : s.a <;> cases hb : s.b <;> cases ht : turn s.control.running s.slot <;>
      simp [advance, poll, h, ha, hb, ht, serve, Receipt.jobs, Machine.drained]

theorem veto_once (s u : Machine) (j : Job) (credit : Bool) (r : Report)
    (ok : advance s .poll = (u, .done j credit r)) (v : j.2.veto = true) :
    u.selector = .cold ∧ r.result = reference j.2 ∧
    r.work = (prepare s.selector (issue j.2 credit)).work ∧
    r.rollback = (prepare s.selector (issue j.2 credit)).next.ready := by
  have eq : r = step s.selector (issue j.2 credit) ∧ u.selector = r.next := by
    simp only [advance, poll] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok; exact ⟨rfl,rfl⟩
      · cases ok; exact ⟨rfl,rfl⟩
      · split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩
  rw [eq.2, eq.1]
  obtain ⟨cold,result,rollback,work⟩ := veto_fallback s.selector (issue j.2 credit) v
  exact ⟨cold,result,work,rollback⟩

theorem reports_eq (s : Machine) (cs : List Command) (hs : Bounded s) :
    let rs := (replay s cs).2
    rs.flatMap Receipt.reports = trace s.selector (rs.flatMap Receipt.issued) :=
  (history s false cs hs).selector

/-- Compare to a pair run with a separately priced scheduler. At equal
scheduler cost this reduces to the selector's saved-word test. -/
theorem break_even (p : Tariff) (s : Machine) (cs : List Command) (hs : Bounded s)
    (fixedScheduler : Nat) :
    let rs := (replay s cs).2
    let logs := rs.flatMap Receipt.reports
    total p rs < fixedScheduler + p.calls.baseline (rs.flatMap Receipt.issued) ↔
      scheduler p rs + p.calls.setup + (logs.map p.calls.overhead).sum <
        fixedScheduler + (logs.filter (fun r => r.next.ready)).length * p.calls.wordCost := by
  have h := Adaptive.accounting p.calls s.selector ((replay s cs).2.flatMap Receipt.issued)
  dsimp only [total]
  rw [reports_eq s cs hs]
  omega

end AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume
