import AxiomLang.RecompileRV64Session
import AxiomProofs.RecompileRV64Cooldown
import AxiomProofs.RecompileRV64Lifecycle

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair

theorem session_control (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session) (op : Change) :
    let r := sessionTick bank pin p s (.manage op)
    r.publication = none ∧ r.probed = false ∧
    r.event = some (change pin s.phase op).2 ∧ r.next.phase = (change pin s.phase op).1 ∧
    r.next.state.queues.active = s.state.queues.active ∧
    (r.cleared = true ↔ s.policy pin ≠ r.next.policy pin) ∧
    (r.cleared = false → r.next.state = s.state) ∧
    ∀ t, (r.next.state.queues.line t).cursor = (s.state.queues.line t).cursor ∧
      (r.next.state.queues.line t).released = (s.state.queues.line t).released ∧
      (r.cleared = true → (r.next.state.queues.line t).cache = none ∧
        r.next.state.get t = .clear) := by
  dsimp only [sessionTick]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · split <;> rfl
  · exact bne_iff_ne
  · intro h
    rw [h]
    rfl
  · intro t
    split
    · cases t <;> exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
    · exact ⟨rfl,rfl,fun h => False.elim (by contradiction)⟩

theorem session_add (bank : Table) (pin offer : PolicyId) (p : Strategy) (s : Session)
    (credit : Bool) :
    let r := sessionTick bank pin p s (.manage (.add offer credit))
    (r.event = some .added ↔ credit = true ∧ offer = pin ∧ pin = fairId) ∧
    (r.event ≠ some .added → r.next.phase = .builtin) := by
  simp only [sessionTick,Option.some.injEq,ne_eq]
  exact add_checked pin offer s.phase credit

theorem session_enable (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session)
    (credit veto : Bool) :
    let r := sessionTick bank pin p s (.manage (.enable credit veto))
    (r.next.phase = .enabled ↔ credit = true ∧ veto = false ∧ s.phase ≠ .builtin ∧
      pin = fairId) ∧ (r.next.phase ≠ .enabled → r.next.phase = .builtin) :=
  enable_checked pin s.phase credit veto

theorem session_pause (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session) :
    sessionTick bank pin p s (.work .pause) = ⟨s,none,none,false,false⟩ := by
  cases p <;> rfl

theorem session_service (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session)
    (t : Bool) (chosen : pick s.state.queues = t) (ready : (s.state.queues.line t).depth ≠ 0) :
    let l := s.state.queues.line t
    let o := Stride.mixed (selectMode p s.state t) l.cache (bank t l.cursor)
    let d := plan (s.policy pin) s.state.queues.active t (s.state.queues.line (!t)).depth
    let r := sessionTick bank pin p s (.work .poll)
    r.publication.map (fun e => (e.job,e.ordinal,e.tag,e.result)) = some (t,l.cursor,d.tag,o) ∧
    r.next.state.queues.active = d.next ∧
    r.next.state.queues.line t = { l with cache := o.next, cursor := l.cursor + 1 } ∧
    r.next.state.queues.line (!t) = s.state.queues.line (!t) ∧
    r.next.state.get (!t) = s.state.get (!t) ∧
    (p = .feedback → r.next.state.get t = (s.state.get t).advance l.cache.isSome o) := by
  simp only [sessionTick,chosen,ite_eq_right ready]
  cases t <;> cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by intro h; cases h <;> rfl⟩

private theorem coldBlocks (m : Mode) (a : Entry)
    (deny : eligible a.window.last = false ∨ a.window.last.checkCredit = false) :
    (stage m none a.window).reports.map Report.block = List.replicate 8 (some (original,2)) := by
  let q := a.window.last
  have scan (xs : List Sample) (pair : Bool) (s : State) (cold : s.ready = false) :
      (trace s (xs.map (call q pair))).map Report.block =
        List.replicate xs.length (some (original,2)) := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      let y := call q pair x
      have next : (step s y).next.ready = false := by
        rcases deny with bad | credit
        · have e : eligible y = false := by
            cases pair
            · exact bad
            · simp [y,eligible,call]
          rw [(reject_no_commit s y e).1]
          rfl
        · cases h : (step s y).next.ready with
          | false => rfl
          | true => exact Bool.noConfusion (cold.symm.trans ((check_budget s y credit).2 h))
      have ok : valid y = true := a.authorized
      rw [List.map_cons,trace,List.map_cons,ih _ next,List.length_cons,List.replicate_succ]
      simp [show call q pair x = y from rfl,Report.block,next,fallback s y next,reference_eq,ok]
  have cold : (seed m none).ready = false := by cases m <;> rfl
  simp only [stage,a.authorized,↓reduceIte]
  change (trace (seed m none) (a.window.samples.map (call q (usePair m none none)))).map
    Report.block = _
  rw [scan _ _ _ cold]
  simp [Window.samples,a.window.width]

/-- First service of either cleared slot cannot slide or use an old
certificate to bypass the new key or the validation allowance. -/
theorem session_cold (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session)
    (t : Bool) (chosen : pick s.state.queues = t) (ready : (s.state.queues.line t).depth ≠ 0)
    (empty : (s.state.queues.line t).cache = none)
    (deny : let q := (bank t (s.state.queues.line t).cursor).window.last
            eligible q = false ∨ q.checkCredit = false) :
    let w := (bank t (s.state.queues.line t).cursor).window
    let r := sessionTick bank pin p s (.work .poll)
    r.publication.map (fun e => (e.result.slid,e.result.reports.map Report.block)) =
      some (false,List.replicate (if w.last.veto then 16 else 8) (some (original,2))) := by
  let a := bank t (s.state.queues.line t).cursor
  let m := selectMode p s.state t
  simp only [sessionTick,chosen,ite_eq_right ready,sessionService,Option.map_some,empty]
  have blocks := coldBlocks m a deny
  have cold : (stage m none a.window).slid = false := by simp [stage,a.authorized,reuseSlot]
  change some ((Stride.mixed m none a).slid,(Stride.mixed m none a).reports.map Report.block) =
    some (false,List.replicate (if a.window.last.veto then 16 else 8) (some (original,2)))
  cases v : a.window.last.veto
  · obtain ⟨_,eq⟩ := Rolling.staged m none Rolling.initial a.window a.authorized
    simp [Stride.mixed,Stride.mixedDraft,v,commit,eq,cold,blocks]
  · have reports := (Rolling.Stride.veto_recount m none a v).2.2.2.2.2.1
    rw [reports,List.map_append]
    simp only [Stride.mixed,Stride.mixedDraft,v,↓reduceIte,cold,blocks,
      Rolling.recovery_blocks _ a.authorized]
    rfl

theorem session_veto (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session)
    (t : Bool) (chosen : pick s.state.queues = t)
    (ready : (s.state.queues.line t).depth ≠ 0)
    (veto : (bank t (s.state.queues.line t).cursor).window.last.veto = true) :
    let l := s.state.queues.line t
    let w := (bank t l.cursor).window
    let trial := Stride.mixedDraft (selectMode p s.state t) l.cache w
    let retry := stage .pair none w
    let r := sessionTick bank pin p s (.work .poll)
    (commit l.cache trial true).published = [] ∧
    r.publication.map (fun e => (e.result.recovered,e.result.published,e.result.reports)) =
      some (true,[Rolling.recount w],trial.reports ++ retry.reports) ∧
    (r.next.state.queues.line t).cache = retry.candidate ∧
    (r.next.state.queues.line t).cursor = l.cursor + 1 ∧
    r.next.state.queues.line (!t) = s.state.queues.line (!t) ∧
    retry.reports.map Report.block = List.replicate 8 (some (original,2)) := by
  obtain ⟨_,_,recovered,next,out,rs,blocks⟩ := Rolling.Stride.veto_recount
    (selectMode p s.state t) (s.state.queues.line t).cache _ veto
  simp only [sessionTick,chosen,ite_eq_right ready]
  cases t <;> exact ⟨rfl,congrArg some (Prod.ext recovered (Prod.ext out rs)),next,rfl,rfl,blocks⟩

private def Sound (bank : Table) (s : Session) (g : Counters) (r : SessionReceipt) : Prop :=
  let u := r.next.state.queues
  let es := r.publication.toList
  Seeded bank u ∧ Inv u (es.foldl observeWait g) ∧
  Audit bank (ord u) (ord s.state.queues) g es ∧ r.probed.toNat ≤ es.length ∧
  ∀ e ∈ es, Rolling.checks e.result.reports ≤
    if (bank e.job e.ordinal).window.last.checkCredit then 1 else 0

/-- The mixed service determines both slots and every observation except
the grant tag. Only alignment of the next dispatch needs the live plan. -/
private theorem serviceSound (bank : Table) (pin : PolicyId) (p : Strategy)
    {s : Session} {g : Counters} (h : Inv s.state.queues g) (seeds : Seeded bank s.state.queues)
    (ready : (s.state.queues.line (pick s.state.queues)).depth ≠ 0) :
    Sound bank s g (sessionTick bank pin p s (.work .poll)) := by
  have a := select_refines_global bank p [.work .poll] (s := s.state) h seeds
  have b := (local_refines_global bank (s.policy pin) [.poll] h).1
  simp only [selectRun,selectTick,mixedTick,ite_eq_right ready,List.append_nil,
    Nat.add_zero,Option.toList_some,List.foldl_cons,List.foldl_nil,Audit] at a
  simp only [run,tick,ite_eq_right ready,List.append_nil,Option.toList_some,
    List.foldl_cons,List.foldl_nil] at b
  obtain ⟨seed,inv,audit,probes,cap⟩ := a
  simp only [Sound,sessionTick,ite_eq_right ready]
  refine ⟨seed,⟨b.aligned,inv.bound,inv.empty,inv.cursors,inv.capacity,inv.safe⟩,
    audit,probes,?_⟩
  intro e mem
  rcases List.mem_singleton.mp mem with rfl
  simp only [List.mem_singleton,forall_eq] at cap
  exact cap

private theorem stepSound (bank : Table) (pin : PolicyId) (p : Strategy)
    {s : Session} {g : Counters} (h : Inv s.state.queues g) (seeds : Seeded bank s.state.queues)
    (c : Command) : Sound bank s g (sessionTick bank pin p s c) := by
  cases c with
  | manage op =>
    simp only [Sound,sessionTick,Option.toList_none,List.foldl_nil]
    split
    · refine ⟨?_,⟨h.aligned,h.bound,?_,?_,?_,?_⟩,?_,
        Nat.le_refl _,by simp⟩
      · intro t
        cases t <;> simp [System.line,invalidate,suspend,System.put]
      · intro t; cases t <;> first | exact h.empty false | exact h.empty true
      · intro t; cases t <;> first | exact h.cursors false | exact h.cursors true
      · intro t; cases t <;> first | exact h.capacity false | exact h.capacity true
      · intro t
        cases t <;> exact Rolling.initial
      · change ord _ = _
        funext t
        cases t <;> rfl
    · exact ⟨seeds,h,rfl,Nat.le_refl _,by simp⟩
  | work a =>
    cases a with
    | arrive t =>
      have step := select_refines_global bank p [.work (.arrive t)] (s := s.state) h seeds
      simp only [selectRun,List.append_nil,Nat.add_zero] at step
      exact step
    | pause =>
      rw [session_pause]
      exact ⟨seeds,h,rfl,Nat.le_refl _,by simp⟩
    | poll =>
      by_cases e : (s.state.queues.line (pick s.state.queues)).depth = 0
      · simp only [sessionTick,ite_eq_left e]
        exact ⟨seeds,h,rfl,Nat.le_refl _,by simp⟩
      · exact serviceSound bank pin p h seeds e

theorem session_refines_global (bank : Table) (pin : PolicyId) (p : Strategy) (cs : List Command)
    {s : Session} {g : Counters} (h : Inv s.state.queues g) (seeds : Seeded bank s.state.queues) :
    let r := sessionRun bank pin p s cs
    Seeded bank r.last.state.queues ∧ Inv r.last.state.queues (r.events.foldl observeWait g) ∧
    Audit bank (ord r.last.state.queues) (ord s.state.queues) g r.events ∧
    r.probes ≤ r.events.length ∧
    ∀ e ∈ r.events, Rolling.checks e.result.reports ≤
      if (bank e.job e.ordinal).window.last.checkCredit then 1 else 0 := by
  induction cs generalizing s g with
  | nil => exact ⟨seeds,h,rfl,Nat.le_refl _,by simp [sessionRun]⟩
  | cons c cs ih =>
    obtain ⟨next,inv,audit,probes,cap⟩ := stepSound bank pin p h seeds c
    obtain ⟨last,tail,rest,n,caps⟩ := ih inv next
    simp only [sessionRun,List.foldl_append,List.length_append]
    refine ⟨last,tail,?_,Nat.add_le_add probes n,?_⟩
    · cases e : (sessionTick bank pin p s c).publication <;>
        simp only [e,Option.toList_none,Option.toList_some,Audit,List.cons_append,
          List.nil_append,List.foldl_cons,List.foldl_nil] at audit rest ⊢
      · rw [← audit]
        exact rest
      · rw [audit.2] at rest
        exact ⟨audit.1,rest⟩
    · intro e mem
      exact (List.mem_append.mp mem).elim (cap e) (caps e)

theorem session_budget (bank : Table) (pin : PolicyId) (p : Strategy) (cs : List Command) :
    let r := sessionRun bank pin p {} cs
    r.probes ≤ r.events.length ∧
    r.events.length = r.last.state.queues.a.cursor + r.last.state.queues.b.cursor ∧
    r.events.length ≤ 32 := by
  have count (last i g : Counters) (es : List Publication) (h : Audit bank last i g es) :
      i false + i true + es.length = last false + last true := by
    induction es generalizing i g with
    | nil => change last = i at h; simp [h]
    | cons e es ih =>
      rw [Audit] at h
      have tail := ih _ _ h.2
      cases job : e.job <;> simp [bump,job] at tail <;> simp only [List.length_cons] <;> omega
  obtain ⟨_,inv,audit,probes,_⟩ :=
    session_refines_global bank pin p cs (s := {}) initial (mixed_initial bank).2
  have eq := count _ _ _ _ audit
  simp only [ord,System.line,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at eq
  refine ⟨probes,eq,?_⟩
  rw [eq]
  exact Nat.add_le_add (Nat.le_trans (inv.cursors false) (inv.capacity false))
    (Nat.le_trans (inv.cursors true) (inv.capacity true))

private theorem debt (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session)
    (c : Command) (g : Counters) (t : Bool) (ready : 0 < (s.state.queues.line t).depth) :
    let r := sessionTick bank pin p s c
    (∀ e ∈ r.publication.toList, e.job ≠ t) →
    0 < (r.next.state.queues.line t).depth ∧
      r.publication.toList.foldl observeWait g t = g t + r.publication.toList.length := by
  dsimp only
  cases c with
  | manage op =>
    obtain ⟨_,_,_,_,_,_,_,lines⟩ := session_control bank pin p s op
    intro _
    refine ⟨?_,rfl⟩
    rwa [Line.depth,(lines t).1,(lines t).2.1]
  | work a =>
    cases a with
    | pause => rw [session_pause]; exact fun _ => ⟨ready,rfl⟩
    | arrive u =>
      intro _
      refine ⟨?_,rfl⟩
      change 0 < ((release s.state.queues u).line t).depth
      dsimp only [release]
      split
      · cases t <;> cases u <;> simp [System.line,System.put,Line.depth] at ready ⊢ <;> omega
      · exact ready
    | poll =>
      simp only [sessionTick]
      split
      · exact fun _ => ⟨ready,rfl⟩
      · intro miss
        have ne : pick s.state.queues ≠ t := miss _ (List.mem_singleton_self _)
        have peer : (!pick s.state.queues) = t := by
          cases t <;> cases j : pick s.state.queues <;> simp [j] at ne ⊢
        subst t
        refine ⟨?_,?_⟩
        · cases e : pick s.state.queues <;> rw [e] at ready <;> exact ready
        · simp [sessionService,observeWait,mark,ready]

theorem session_wait (bank : Table) (pin : PolicyId) (p : Strategy) (cs : List Command)
    {s : Session} {g : Counters} (h : Inv s.state.queues g) (seeds : Seeded bank s.state.queues)
    (t : Bool) (ready : 0 < (s.state.queues.line t).depth)
    (miss : ∀ e ∈ (sessionRun bank pin p s cs).events, e.job ≠ t) :
    g t + (sessionRun bank pin p s cs).events.length ≤ 2 := by
  induction cs generalizing s g with
  | nil => exact h.bound t
  | cons c cs ih =>
    obtain ⟨next,inv,_⟩ := stepSound bank pin p h seeds c
    simp only [sessionRun,List.mem_append,List.length_append] at miss ⊢
    obtain ⟨still,inc⟩ := debt bank pin p s c g t ready (fun e he => miss e (Or.inl he))
    have bound := ih inv next still (fun e he => miss e (Or.inr he))
    rw [inc,Nat.add_assoc] at bound
    exact bound

theorem session_wait_two (bank : Table) :
    let s := (sessionRun bank fairId .feedback {} [.work (.arrive false),.work (.arrive false),
      .work (.arrive false),.work .poll,.work (.arrive true)]).last
    0 < s.state.queues.b.depth ∧
    ((sessionRun bank fairId .feedback s [.work .poll,.manage (.add fairId true),
      .manage (.enable true false),.work .pause,.manage .revert,.work .poll]).events.map
        fun e => (e.job,e.waited)) = [(false,1),(false,2)] := by
  simp [sessionRun,sessionTick,sessionService,selectTick,mixedTick,invalidate,suspend,release,pick,
    Session.policy,Live.policy,change,System.line,System.put,Line.depth,plan,grant]

/-- A depth-read deduction is possible only on an actual new dispatch.
Offline control history is charged to input, even after both queues drain. -/
theorem session_ledger (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session)
    (cs : List Command) :
    let r := sessionRun bank pin p s cs
    r.builtinGrants ≤ dispatches r.events ∧ r.resets ≤ r.controls.length ∧
    r.controls.length + r.events.length ≤ cs.length := by
  induction cs generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons c cs ih =>
    let r := sessionTick bank pin p s c
    have unit : r.cleared.toNat ≤ r.event.toList.length ∧
        r.event.toList.length + r.publication.toList.length ≤ 1 := by
      cases c with
      | manage op =>
        exact ⟨Bool.toNat_le _,Nat.le_refl _⟩
      | work a =>
        refine ⟨Nat.le_refl _,?_⟩
        change 0 + (sessionTick bank pin p s (.work a)).publication.toList.length ≤ 1
        cases (sessionTick bank pin p s (.work a)).publication <;> simp
    have grant : (s.policy pin == .four && r.publication.any (·.tag != 0)).toNat ≤
        dispatches r.publication.toList := by
      cases e : r.publication with
      | none => simp [dispatches]
      | some x =>
        simp only [dispatches,Option.toList_some,Option.any_some,List.countP_cons,List.countP_nil]
        cases s.policy pin == .four <;> cases x.tag != 0 <;> decide
    obtain ⟨g,h,k⟩ := ih r.next
    simp only [sessionRun,List.length_append,List.length_cons,dispatches,List.countP_append]
    refine ⟨Nat.add_le_add grant g,Nat.add_le_add unit.1 h,?_⟩
    unfold r at k unit
    omega

theorem session_break_even (unit : Nat) (bank : Table) (pin : PolicyId) (cs : List Command) :
    let bill := fun a b => sessionCost unit (.fixed a b) cs
      (sessionRun bank pin (.fixed a b) {} cs)
    let best := min (min (bill false false) (bill true true))
      (min (bill true false) (bill false true))
    let r := sessionRun bank pin .feedback {} cs
    (∀ a b, sessionCost unit .feedback cs r < bill a b) ↔
      unit * sessionOps cs r < best - sessionCost 0 .feedback cs r := by
  have compare (base extra : Nat) (cost : Bool → Bool → Nat) :
      (∀ a b, base + extra < cost a b) ↔ extra <
        min (min (cost false false) (cost true true)) (min (cost true false) (cost false true)) -
          base := by
    rw [Bool.forall_bool,Bool.forall_bool,Bool.forall_bool]
    omega
  intro bill best r
  have eq : sessionCost unit .feedback cs r =
      sessionCost 0 .feedback cs r + unit * sessionOps cs r := by
    simp only [sessionCost,Nat.zero_mul,Nat.add_zero]
  rw [eq]
  exact compare _ _ bill

end AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair
