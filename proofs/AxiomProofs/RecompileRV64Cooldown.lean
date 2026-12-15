import AxiomLang.RecompileRV64Cooldown
import AxiomProofs.RecompileRV64Mixed

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair

theorem cooldown_bound (v : Cooldown) :
    v ∈ [Cooldown.clear,.missed,.skipTwo,.skipOne] ∧
    (v.mode = .rolling ∨ v.mode = .compact) := by
  cases v <;> decide

theorem cooldown_retry (first o a b : Outcome)
    (start : first.slid = false) (accepted : first.recovered = false)
    (miss : o.slid = false) (ok : o.recovered = false) :
    let v := (Cooldown.clear.advance true first).advance true o
    let u := v.advance true a
    v.mode = .compact ∧ u.mode = .compact ∧ (u.advance true b).mode = .rolling := by
  simp [Cooldown.advance,Cooldown.mode,start,accepted,miss,ok]

theorem select_pause (bank : Table) (p : Strategy) (s : Tracker) :
    selectTick bank p s (.work .pause) = ⟨s,none,false⟩ := by cases p <;> rfl

theorem select_suspend (bank : Table) (s : Tracker) (t : Bool) :
    let r := selectTick bank .feedback s (.suspend t)
    r.publication = none ∧ r.next.queues = suspend s.queues t ∧
    r.next.get t = .clear ∧ r.next.get (!t) = s.get (!t) := by
  cases t <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem select_service (bank : Table) (s : Tracker) (t : Bool) (chosen : pick s.queues = t)
    (ready : (s.queues.line t).depth ≠ 0) :
    let r := selectTick bank .feedback s (.work .poll)
    let l := s.queues.line t
    let o := Stride.mixed (s.get t).mode l.cache (bank t l.cursor)
    r.publication.map Publication.result = some o ∧
    r.next.get t = (s.get t).advance l.cache.isSome o ∧
    r.next.get (!t) = s.get (!t) ∧ r.next.queues.line (!t) = s.queues.line (!t) ∧
    (r.next.queues.line t).cursor = l.cursor + 1 ∧ (r.next.queues.line t).cache = o.next := by
  simp only [selectTick,selectMode,mixedTick,chosen,ite_eq_right ready]
  cases t <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem select_veto (bank : Table) (s : Tracker) (t : Bool) (chosen : pick s.queues = t)
    (ready : (s.queues.line t).depth ≠ 0)
    (veto : (bank t (s.queues.line t).cursor).window.last.veto = true) :
    let r := selectTick bank .feedback s (.work .poll)
    let l := s.queues.line t
    let w := (bank t l.cursor).window
    let trial := Stride.mixedDraft (s.get t).mode l.cache w
    let retry := stage .pair none w
    (commit l.cache trial true).published = [] ∧
    r.publication.map (fun e => (e.result.recovered,e.result.published,e.result.reports)) =
      some (true,[Rolling.recount w],trial.reports ++ retry.reports) ∧
    (r.next.queues.line t).cache = retry.candidate ∧
    retry.reports.map Report.block = List.replicate 8 (some (original,2)) := by
  obtain ⟨pub,_,_,_,_,slot⟩ := select_service bank s t chosen ready
  obtain ⟨_,_,recovered,next,out,rs,blocks⟩ := Rolling.Stride.veto_recount
    (s.get t).mode (s.queues.line t).cache _ veto
  refine ⟨rfl,?_,slot.trans next,blocks⟩
  simpa only [Option.map_map,Function.comp_def,Option.map_some,recovered,out,rs] using
    congrArg (Option.map fun o : Outcome => (o.recovered,o.published,o.reports)) pub

/-- Project each decision onto one certified mixed step. The chosen mode
may differ at every step, with no equality assumption on the two slots. -/
private theorem projection (bank : Table) (p : Strategy) (s : Tracker) (c : MixedAction) :
    let r := selectTick bank p s c
    ∃ m, mixedTick bank m s.queues c = (r.next.queues,r.publication) ∧
      r.probed = (r.publication.isSome && m.slides) := by
  unfold selectTick
  dsimp only
  exact ⟨_,rfl,rfl⟩

theorem select_refines_global (bank : Table) (p : Strategy) (cs : List MixedAction)
    {s : Tracker} {g : Counters} (h : Inv s.queues g) (seeds : Seeded bank s.queues) :
    let r := selectRun bank p s cs
    Seeded bank r.last.queues ∧ Inv r.last.queues (r.events.foldl observeWait g) ∧
    Audit bank (ord r.last.queues) (ord s.queues) g r.events ∧
    r.probes ≤ r.events.length ∧
    ∀ e ∈ r.events, Rolling.checks e.result.reports ≤
      if (bank e.job e.ordinal).window.last.checkCredit then 1 else 0 := by
  induction cs generalizing s g with
  | nil => exact ⟨seeds,h,rfl,Nat.le_refl _,by simp [selectRun]⟩
  | cons c cs ih =>
    obtain ⟨m,eq,probe⟩ := projection bank p s c
    have step := mixed_refines_global bank m [c] h seeds
    simp only [mixedRun,eq,List.append_nil] at step
    dsimp only [selectRun]
    cases pub : (selectTick bank p s c).publication with
    | none =>
      simp only [pub,Option.toList_none,List.foldl_nil,Audit] at step
      rw [probe,pub,← step.2.2.1]
      simpa using ih step.2.1 step.1
    | some e =>
      simp only [pub,Option.toList_some,List.foldl_cons,List.foldl_nil,Audit] at step
      obtain ⟨next,inv,⟨ok,inc⟩,cap⟩ := step
      obtain ⟨last,tail,audit,probes,caps⟩ := ih inv next
      rw [inc] at audit
      refine ⟨last,tail,⟨ok,audit⟩,?_,?_⟩
      · simp only [Option.toList_some,List.cons_append,List.nil_append,List.length_cons]
        cases (selectTick bank p s c).probed <;> simp <;> omega
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact cap _ (by simp)
        · exact caps x rest

theorem select_budget (bank : Table) (p : Strategy) (cs : List MixedAction) :
    let r := selectRun bank p {} cs
    r.probes ≤ r.events.length ∧
    r.events.length = r.last.queues.a.cursor + r.last.queues.b.cursor ∧ r.events.length ≤ 32 := by
  have count (last i g : Counters) (es : List Publication) (h : Audit bank last i g es) :
      i false + i true + es.length = last false + last true := by
    induction es generalizing i g with
    | nil => change last = i at h; simp [h]
    | cons e es ih =>
      rw [Audit] at h
      have tail := ih _ _ h.2
      cases job : e.job <;> simp [bump,job] at tail <;> simp only [List.length_cons] <;> omega
  obtain ⟨_,inv,audit,probes,_⟩ := select_refines_global bank p cs (s := {}) initial (mixed_initial bank).2
  have eq := count _ _ _ _ audit
  simp only [ord,System.line,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at eq
  refine ⟨probes,eq,?_⟩
  rw [eq]
  exact Nat.add_le_add (Nat.le_trans (inv.cursors false) (inv.capacity false))
    (Nat.le_trans (inv.cursors true) (inv.capacity true))

private theorem debt (bank : Table) (m : Mode) (s : System) (c : MixedAction)
    (g : Counters) (t : Bool) (ready : 0 < (s.line t).depth) :
    let r := mixedTick bank m s c
    (∀ e ∈ r.2.toList, e.job ≠ t) →
    0 < (r.1.line t).depth ∧ r.2.toList.foldl observeWait g t = g t + r.2.toList.length := by
  dsimp only
  cases c with
  | suspend u =>
    intro _
    cases t <;> cases u <;> exact ⟨ready,rfl⟩
  | work a =>
    cases a with
    | pause => exact fun _ => ⟨ready,rfl⟩
    | arrive u =>
      intro _
      refine ⟨?_,rfl⟩
      change 0 < ((release s u).line t).depth
      unfold release
      dsimp only
      split
      · cases t <;> cases u <;> simp [System.line,System.put,Line.depth] at ready ⊢ <;> omega
      · exact ready
    | poll =>
      simp only [mixedTick]
      split
      · exact fun _ => ⟨ready,rfl⟩
      · intro miss
        have ne : pick s ≠ t := miss (mixedWindow bank m s (pick s)).2 (by simp)
        have peer : (!pick s) = t := by cases t <;> cases j : pick s <;> simp [j] at ne ⊢
        subst t
        refine ⟨?_,?_⟩
        · rw [(mixed_isolation bank m s (pick s)).1]
          exact ready
        · simp [observeWait,mark,mixedWindow,ready]

/-- Even an explicit suspension or a cooldown in progress cannot erase
the number of publications already waited by the other ready head. -/
theorem select_wait (bank : Table) (p : Strategy) (cs : List MixedAction)
    {s : Tracker} {g : Counters} (h : Inv s.queues g) (seeds : Seeded bank s.queues)
    (t : Bool) (ready : 0 < (s.queues.line t).depth)
    (miss : ∀ e ∈ (selectRun bank p s cs).events, e.job ≠ t) :
    g t + (selectRun bank p s cs).events.length ≤ 2 := by
  induction cs generalizing s g with
  | nil => exact h.bound t
  | cons c cs ih =>
    obtain ⟨m,eq,_⟩ := projection bank p s c
    have step := mixed_refines_global bank m [c] h seeds
    have d := debt bank m s.queues c g t ready
    simp only [mixedRun,eq,List.append_nil] at step d
    simp only [selectRun,List.mem_append,List.length_append] at miss ⊢
    obtain ⟨still,inc⟩ := d (fun e he => miss e (Or.inl he))
    have bound := ih step.2.1 step.1 still (fun e he => miss e (Or.inr he))
    rw [inc,Nat.add_assoc] at bound
    exact bound

theorem select_wait_two (bank : Table) :
    let s := (selectRun bank .feedback {} [.work (.arrive false),.work (.arrive false),
      .work (.arrive false),.work .poll,.work (.arrive true)]).last
    0 < s.queues.b.depth ∧
    ((selectRun bank .feedback s [.work .poll,.suspend false,.work .pause,.work .poll]).events.map
      fun e => (e.job,e.waited)) = [(false,1),(false,2)] := by
  simp [selectRun,selectTick,mixedTick,suspend,release,pick,mixedWindow,System.line,System.put,
    Line.depth,plan,grant]

/-- Strict savings for every fixed assignment on this same cold input
iff the unpriced selector margin covers all reads, updates and resets. -/
theorem select_break_even (price : Rolling.Tariff) (unit : Nat) (bank : Table)
    (cs : List MixedAction) :
    let bill := fun a b => selectCost price unit (.fixed a b)
      cs (selectRun bank (.fixed a b) {} cs)
    let best := min (min (bill false false) (bill true true))
      (min (bill true false) (bill false true))
    let r := selectRun bank .feedback {} cs
    (∀ a b, selectCost price unit .feedback cs r < bill a b) ↔
      unit * feedbackOps cs r < best - selectCost price 0 .feedback cs r := by
  dsimp only
  rw [Bool.forall_bool, Bool.forall_bool, Bool.forall_bool]
  simp only [selectCost,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
  omega

end AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair
