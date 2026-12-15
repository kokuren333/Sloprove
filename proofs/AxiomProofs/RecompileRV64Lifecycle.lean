import AxiomLang.RecompileRV64Lifecycle
import AxiomProofs.RecompileRV64Fair

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair

theorem add_checked (pin offer : PolicyId) (p : Phase) (credit : Bool) :
    let r := change pin p (.add offer credit)
    (r.2 = .added ↔ credit = true ∧ offer = pin ∧ pin = fairId) ∧
    (r.2 ≠ .added → r.1 = .builtin) := by
  cases credit <;> simp [change]
  split <;> simp_all

theorem enable_checked (pin : PolicyId) (p : Phase) (credit veto : Bool) :
    let r := change pin p (.enable credit veto)
    (r.1 = .enabled ↔ credit = true ∧ veto = false ∧ p ≠ .builtin ∧ pin = fairId) ∧
    (r.1 ≠ .enabled → r.1 = .builtin) := by
  cases credit <;> cases veto <;> simp [change]
  split <;> simp_all

theorem control_preserves_pending (bank : Table) (pin : PolicyId) (s : Live) (op : Change) :
    let r := liveTick bank pin s (.manage op)
    r.next.queues = s.queues ∧ r.publication = none ∧
    r.event = some (change pin s.phase op).2 ∧ r.next.phase = (change pin s.phase op).1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem revert_preserves_pending (bank : Table) (pin : PolicyId) (s : Live) :
    liveTick bank pin s (.manage .revert) =
      ⟨⟨s.queues, .builtin⟩, some .reverted, none⟩ ∧
    (liveTick bank pin s (.manage .disable)).next.policy pin = .four ∧
    (liveTick bank pin s (.manage (.enable true true))).next = ⟨s.queues, .builtin⟩ := by
  cases hp : s.phase <;> simp [liveTick, change, hp, Command.action, tick, Live.policy]

/-- A continuing grant is independent of the selected next policy. -/
theorem unfinished_grant (bank : Table) (q q' : Quantum) (s : System)
    (left : s.active.left ≠ 0) (same : s.active.job = pick s) :
    tick bank q s .poll = tick bank q' s .poll := by
  have eq (depth : Nat) : plan q s.active (pick s) depth = plan q' s.active (pick s) depth := by
    simp [plan, left, ← same]
  simp only [tick, serveWindow, eq]

theorem veto_single_publication (bank : Table) (pin : PolicyId) (s : Live)
    (ready : (s.queues.line (pick s.queues)).depth ≠ 0)
    (veto : (bank (pick s.queues) (ord s.queues (pick s.queues))).window.last.veto = true) :
    let t := pick s.queues
    let l := s.queues.line t
    let w := (bank t l.cursor).window
    let r := liveTick bank pin s (.work .poll)
    (commit l.cache (stage .rolling l.cache w) w.last.veto).published = [] ∧
    (∃ e, r.publication = some e ∧ e.job = t ∧ e.ordinal = l.cursor ∧
      e.result.published = [Rolling.recount w] ∧ e.result.recovered = true ∧
      e.result.reports = (stage .rolling l.cache w).reports ++ (stage .pair none w).reports) ∧
    ord r.next.queues t = l.cursor + 1 ∧ r.next.queues.line (!t) = s.queues.line (!t) := by
  obtain ⟨empty,_,out,recov,reports,inc,peerEq,_⟩ :=
    retry_preserves_wait bank (s.policy pin) s.queues (pick s.queues) (fun _ => 0) veto
  simp only [liveTick, Command.action, tick, ite_eq_right ready]
  exact ⟨empty, ⟨_,rfl,rfl,rfl,out,recov,reports⟩, inc, peerEq⟩

private theorem join_audits {bank : Table} {i j k g : Counters} {a b : List Publication}
    (ha : Audit bank j i g a) (hb : Audit bank k j (a.foldl observeWait g) b) :
    Audit bank k i g (a ++ b) := by
  induction a generalizing i g with
  | nil =>
    change j = i at ha
    subst j
    exact hb
  | cons e es ih =>
    rw [Audit] at ha
    exact ⟨ha.1, ih ha.2 hb⟩

/-- Compose singleton fixed-policy runs. The global history crosses
management commands even when both the slot and the grant change. -/
theorem lifecycle_refines_global (bank : Table) (pin : PolicyId) (cs : List Command)
    {s : Live} {g : Counters} (h : Inv s.queues g) :
    let r := lifecycle bank pin s cs
    Inv r.1.queues (r.2.foldl observeWait g) ∧ Audit bank (ord r.1.queues) (ord s.queues) g r.2 := by
  induction cs generalizing s g with
  | nil => exact ⟨h,rfl⟩
  | cons c cs ih =>
    obtain ⟨inv,audit⟩ := local_refines_global bank (s.policy pin) [c.action] h
    simp only [run, List.append_nil] at inv audit
    obtain ⟨last,tail⟩ := ih (s := (liveTick bank pin s c).next) inv
    simp only [lifecycle, List.foldl_append]
    exact ⟨last, join_audits audit tail⟩

private theorem pending_step (bank : Table) (q : Quantum) (s : System) (a : Action)
    (g : Counters) (t : Bool) (ready : 0 < (s.line t).depth)
    (miss : ∀ e ∈ (tick bank q s a).2.toList, e.job ≠ t) :
    let r := tick bank q s a
    0 < (r.1.line t).depth ∧ (r.2.toList.foldl observeWait g) t = g t + r.2.toList.length := by
  cases a with
  | pause => exact ⟨ready,rfl⟩
  | arrive u =>
    refine ⟨?_,rfl⟩
    simp only [tick, release]
    split
    · cases u <;> cases t <;> simp [System.put, System.line, Line.depth] at ready ⊢ <;> omega
    · exact ready
  | poll =>
    simp only [tick] at miss ⊢
    split
    · exact ⟨ready,rfl⟩
    · rename_i h
      rw [ite_eq_right h] at miss
      have ne : pick s ≠ t := miss _ (List.mem_singleton_self _)
      cases ht : t <;> cases hp : pick s <;>
        simp [ht,hp,serveWindow,System.line,System.put,observeWait,mark] at ne ready ⊢ <;>
        simp [ready, Nat.ne_of_gt ready]

/-- On any suffix with an unserved ready head, count even publications
before a policy switch, including the head's wait at suffix entry. -/
theorem lifecycle_wait (bank : Table) (pin : PolicyId) (cs : List Command)
    {s : Live} {g : Counters} (h : Inv s.queues g) (t : Bool)
    (ready : 0 < (s.queues.line t).depth)
    (miss : ∀ e ∈ (lifecycle bank pin s cs).2, e.job ≠ t) :
    g t + (lifecycle bank pin s cs).2.length ≤ 2 := by
  induction cs generalizing s g with
  | nil => exact h.bound t
  | cons c cs ih =>
    simp only [lifecycle, List.mem_append, List.length_append] at miss ⊢
    have inv := (lifecycle_refines_global bank pin [c] h).1
    simp only [lifecycle, List.append_nil] at inv
    obtain ⟨still,inc⟩ := pending_step bank (s.policy pin) s.queues c.action g t ready
      (fun e he => miss e (Or.inl he))
    have bound := ih inv still (fun e he => miss e (Or.inr he))
    simp only [liveTick] at bound ⊢
    rw [← Nat.add_assoc, ← inc]
    exact bound

private theorem audit_budget (bank : Table) (last i g : Counters) (es : List Publication)
    (h : Audit bank last i g es) :
    i false + i true + es.length = last false + last true ∧
    (es.map fun e => e.result.reports.length).sum ≤ 16 * es.length ∧
    (es.map fun e => Schedule.words e.result.reports).sum ≤ 32 * es.length := by
  induction es generalizing i g with
  | nil =>
    change last = i at h
    simp [h]
  | cons e es ih =>
    rw [Audit] at h
    obtain ⟨eq,reports,words⟩ := ih _ _ h.2
    have ⟨_,_,_,_,_,nr,nw⟩ := h.1
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    cases job : e.job <;> simp [bump, job] at eq <;> omega

theorem lifecycle_resources (bank : Table) (pin : PolicyId) (cs : List Command) :
    let r := lifecycle bank pin {} cs
    r.2.length = r.1.queues.a.cursor + r.1.queues.b.cursor ∧ r.2.length ≤ 32 ∧
    (r.2.map fun e => e.result.reports.length).sum ≤ 16 * r.2.length ∧
    (r.2.map fun e => Schedule.words e.result.reports).sum ≤ 32 * r.2.length := by
  obtain ⟨inv,audit⟩ := lifecycle_refines_global bank pin cs (s := {}) initial
  obtain ⟨eq,nr,nw⟩ := audit_budget _ _ _ _ _ audit
  simp only [ord, System.line, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at eq
  refine ⟨eq,?_,nr,nw⟩
  rw [eq]
  exact Nat.add_le_add (Nat.le_trans (inv.cursors false) (inv.capacity false))
    (Nat.le_trans (inv.cursors true) (inv.capacity true))

theorem lifecycle_validation (bank : Table) (pin : PolicyId) (s : Live) (c : Command)
    (e : Publication) (out : (liveTick bank pin s c).publication = some e) :
    Rolling.checks e.result.reports ≤
      if (bank e.job e.ordinal).window.last.checkCredit then 1 else 0 := by
  simp only [liveTick] at out
  cases ha : c.action <;> rw [ha] at out <;> simp only [tick] at out
  · contradiction
  · contradiction
  · split at out
    · contradiction
    · cases out
      exact Rolling.validation_budget ..

theorem lifecycle_wait_two (bank : Table) :
    let s := (lifecycle bank fairId {} [.work (.arrive false), .work (.arrive false),
      .work (.arrive false), .work (.arrive false), .work .poll, .work (.arrive true)]).1
    let r := lifecycle bank fairId s [.work .poll, .work .pause, .manage (.add fairId true),
      .manage (.enable true false), .manage .disable, .manage .revert, .work .poll, .work .poll]
    0 < s.queues.b.depth ∧ (r.2.map fun e => (e.job,e.waited,e.tag)) =
      [(false,1,0),(false,2,0),(true,1,4)] := by
  simp [lifecycle, liveTick, Command.action, change, Live.policy, tick, release, pick, serveWindow,
    System.line, System.put, Line.depth, plan, grant]

/-- Conditional comparison on completed traces of equal volume. Even
dropping the premium entirely cannot repay a dominated recurring bill. -/
theorem lifecycle_no_gain (p : Rolling.Tariff) (rates : Schedule.Tariff)
    (bank : Table) (pin : PolicyId) (cs : List Command) (q : Quantum) (n : Nat) :
    let a := (lifecycle bank pin {} cs).2
    let b := (run bank q {} (workload cs)).2
    a.length = b.length → serviceCost p b ≤ serviceCost p a →
    dispatches b ≤ dispatches a → changes b ≤ changes a →
    n * bill p rates (workload cs) b 0 ≤
      n * bill p rates (workload cs) a (premium rates bank pin {} cs) := by
  intro a b volume body grants switches
  have := Nat.mul_le_mul_left rates.dispatch grants
  have := Nat.mul_le_mul_left rates.taskChange switches
  apply Nat.mul_le_mul_left
  unfold bill
  omega

end AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair
