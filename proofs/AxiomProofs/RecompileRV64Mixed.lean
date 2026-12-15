import AxiomLang.RecompileRV64Mixed
import AxiomProofs.RecompileRV64Stride
import AxiomProofs.RecompileRV64Fair

open Recompile Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride

theorem distance_exact (m : Mode) (c : Cache) (w : Window) (d : Nat) (pos : d ≠ 0) :
    distance m c w = d ↔ m.slides = true ∧ eligible w.last = true ∧
    c.stream = w.stream ∧ c.cursor.toNat + d = w.cursor.toNat ∧
    1 ≤ d ∧ d ≤ 3 ∧ c.overlap.drop (d-1) = w.front.take (8-d) := by
  unfold distance
  dsimp only
  constructor
  · split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rintro rfl
      exact ⟨h.1.1,h.1.2,h.2.1,by omega,h.2.2⟩
    · exact fun h => False.elim (pos h.symm)
  · rintro ⟨a,b,k,eq,l,u,o⟩
    have e : w.cursor.toNat - c.cursor.toNat = d := by omega
    simp [a,b,k,e,l,u,o]

private theorem tallyBits (xs : List Sample) : tally (xs.map alert) = (xs.filter alert).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : alert x <;> simp [tally,h] at ih ⊢ <;> exact ih

/-- The removed bits were present. The retained bits name exactly the new
prefix. Even a partial tally of the suffix fits the remaining headroom. -/
theorem extend_exact (prev w : Window) (s : State) (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 3)
    (overlap : (snapshot prev s).overlap.drop (d-1) = w.front.take (8-d)) :
    let c := snapshot prev s
    let xs := w.samples.drop (8-d)
    tally (c.bits.take d) ≤ c.count ∧ c.count - tally (c.bits.take d) ≤ 8-d ∧
    xs.length = d ∧ extend c d (xs.map alert) = (w.samples.map alert, recount w) := by
  have eq : prev.samples.drop d = w.samples.take (8-d) := by
    simp only [snapshot, List.drop_tail, Nat.sub_add_cancel lo] at overlap
    rw [overlap]
    exact (List.take_append_of_le_length (by rw [w.width]; omega)).symm
  have splitCount (xs : List Sample) (n : Nat) :
      (xs.filter alert).length =
        ((xs.take n).filter alert).length + ((xs.drop n).filter alert).length := by
    simpa only [List.filter_append,List.length_append] using congrArg (fun ys => (ys.filter alert).length) (List.take_append_drop n xs).symm
  have old := splitCount prev.samples d
  rw [eq] at old
  have newSum := splitCount w.samples (8-d)
  have bound := List.length_filter_le alert (w.samples.take (8-d))
  have len : w.samples.length = 8 := by simp [Window.samples,w.width]
  rw [List.length_take,len] at bound
  simp only [snapshot,extend,recount,← List.map_take,← List.map_drop,tallyBits,
    eq,← List.map_append,List.take_append_drop,List.length_drop,len,Prod.mk.injEq]
  exact ⟨by omega,by omega,by omega,trivial,by omega⟩

private theorem suffixScan (q : Request) (e : eligible q = true) (xs : List Sample) (s : State) :
    let rs := trace s (xs.map (call q false))
    rs.mapM (contribution q.live) = some (xs.map alert) ∧
    checks rs ≤ if q.checkCredit && !s.ready then 1 else 0 := by
  induction xs generalizing s with
  | nil => simp [trace,checks]
  | cons x xs ih =>
    let a := call q false x
    have ea : eligible a = true := e
    have v : valid a = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ea).1).1
    have bit : contribution q.live (step s a) = some (alert x) := by
      change contribution a.live _ = _
      unfold contribution
      rw [step_sound, reference_eq, ite_eq_left v]
      by_cases hx : x.toInt < 7 <;>
        simp [a,call,observe,Mask.value_eq,mask,hx,alert,Recompile.RV64.word]
    obtain ⟨bits,cap⟩ := ih (step s a).next
    rw [List.map_cons,trace]
    refine ⟨by simp [show call q false x = a from rfl,bit,bits],?_⟩
    change checks (step s a :: trace (step s a).next (xs.map (call q false))) ≤ _
    simp only [checks,List.filter_cons] at cap ⊢
    cases credit : q.checkCredit with
    | false => simp [credit,(check_budget s a credit).1] at cap ⊢; exact cap
    | true =>
      obtain ⟨warm,hot,check,reuse⟩ := progress a ea rfl credit
      cases s with
      | cold =>
        have skip : (step .cold a).work = .skip := by
          simp [step,prepare,ea,show a.veto = false from rfl,State.ready]
        simp [credit,skip,warm,State.ready] at cap ⊢
        exact cap
      | warm =>
        rw [hot] at cap
        simp [credit,check,State.ready] at cap ⊢
        omega
      | hot ok =>
        obtain ⟨ready,work⟩ := reuse (.hot ok) rfl
        rw [ready] at cap
        simp [credit,work,State.ready] at cap ⊢
        exact cap

private def Good (d : Draft) (w : Window) : Prop :=
  (∃ s, d.candidate = some (snapshot w s)) ∧ d.reports.length ≤ 8 ∧
    checks d.reports ≤ if w.last.checkCredit then 1 else 0

private theorem commitReports (old : Option Cache) (d : Draft) (b : Bool) :
    (commit old d b).reports = d.reports := by
  cases b <;> cases h : d.candidate <;> simp [commit,h]

private theorem baseGood (m : Mode) (old : Option Cache) (safe : Safe old)
    (w : Window) (v : valid w.last = true) : Good (stage m old w) w := by
  refine ⟨staged m old safe w v, ?_, ?_⟩
  · rw [stage_budget,ite_eq_left v]
    split <;> decide
  · have cap := validation_budget m old w
    unfold execute at cap
    split at cap <;> simp only [commitReports,checks,List.filter_append,List.length_append] at cap ⊢
    · exact Nat.le_trans (Nat.le_add_right ..) cap
    · exact cap

private theorem draftGood (m : Mode) (old : Option Cache) (safe : Safe old)
    (w : Window) (v : valid w.last = true) : Good (mixedDraft m old w) w := by
  cases old with
  | none => exact baseGood m none safe w v
  | some c =>
    obtain ⟨prev,s,rfl⟩ := safe c rfl
    let c := snapshot prev s
    let d := distance m c w
    simp only [mixedDraft]
    split
    · exact baseGood _ _ safe w v
    · rename_i ne
      obtain ⟨_,e,_,_,lo,hi,o⟩ := (distance_exact m c w d ne).mp rfl
      obtain ⟨_,_,len,eq⟩ := extend_exact prev w s d lo hi o
      let xs := w.samples.drop (8-d)
      let start := seed m (some c)
      let rs := trace start (xs.map (call w.last false))
      have n : rs.length = d := (trace_sound ..).1.trans ((List.length_map _).trans len)
      obtain ⟨bits,cap⟩ := suffixScan w.last e xs start
      refine ⟨?_,Nat.le_trans (Nat.le_of_eq n) (by omega),Nat.le_trans cap ?_⟩
      · have last : ∃ r, rs.getLast? = some r := by
          cases h : rs.getLast? with
          | some r => exact ⟨_,rfl⟩
          | none => rw [List.getLast?_eq_none_iff] at h; rw [h] at n; simp at n; omega
        obtain ⟨r,hr⟩ := last
        refine ⟨r.next,?_⟩
        simp only [rs,start,xs,d,c] at bits eq hr
        simp [suffixDraft,bits,eq,hr,-List.map_drop]
        rfl
      · cases w.last.checkCredit <;> simp <;> split <;> decide

theorem veto_recount (m : Mode) (old : Option Cache) (a : Entry)
    (veto : a.window.last.veto = true) :
    let d := mixedDraft m old a.window
    let trial := commit old d a.window.last.veto
    let o := mixed m old a
    let retryDraft := stage .pair none a.window
    trial.next = old ∧ trial.published = [] ∧ o.recovered = true ∧
    o.next = retryDraft.candidate ∧ o.published = [recount a.window] ∧
    o.reports = d.reports ++ retryDraft.reports ∧
    retryDraft.reports.map Report.block = List.replicate 8 (some (original,2)) := by
  obtain ⟨s,h⟩ := staged .pair none initial a.window a.authorized
  simp only [mixed,veto,commit,↓reduceIte,h]
  exact ⟨trivial,trivial,trivial,rfl,rfl,rfl,recovery_blocks _ a.authorized⟩

theorem mixed_reseed (m : Mode) (c : Cache) (a : Entry) (slides : m.slides = true)
    (miss : distance m c a.window = 0) :
    let o := mixed m (some c) a
    o.slid = false ∧ o.reports.map Report.block =
      List.replicate (if a.window.last.veto then 16 else 8) (some (original,2)) := by
  have eq : mixedDraft m (some c) a.window = stage .pair none a.window := by
    simp [mixedDraft,miss,fallbackMode,slides]
    simp [stage,reuseSlot,Option.filter,hit,
      Mode.slides,seed,usePair]
  have cold : (stage .pair none a.window).slid = false := by
    simp [stage,a.authorized,reuseSlot]
  cases veto : a.window.last.veto
  · obtain ⟨s,h⟩ := staged .pair none initial a.window a.authorized
    simp [mixed,veto,eq,commit,h,cold,recovery_blocks _ a.authorized]
  · have reports := (veto_recount m (some c) a veto).2.2.2.2.2.1
    dsimp only
    constructor
    · simp [mixed,veto,eq,cold]
    · rw [reports,eq,List.map_append,recovery_blocks _ a.authorized]
      rfl

theorem mixed_hit (m : Mode) (c : Cache) (a : Entry)
    (hit : distance m c a.window ≠ 0) :
    let o := mixed m (some c) a
    o.slid = true ∧ o.reports.length =
      distance m c a.window + (if a.window.last.veto then 8 else 0) := by
  let d := distance m c a.window
  obtain ⟨_,_,_,_,_,hi,_⟩ := (distance_exact m c a.window d hit).mp rfl
  have eq : mixedDraft m (some c) a.window = suffixDraft m c a.window d := by
    simp [mixedDraft,hit,d]
  have len : (suffixDraft m c a.window d).reports.length = d := by
    simp only [suffixDraft,(trace_sound ..).1,List.length_map,List.length_drop]
    have width : a.window.samples.length = 8 := by simp [Window.samples,a.window.width]
    omega
  cases fault : a.window.last.veto
  · simp only [mixed,fault,Bool.false_eq_true,↓reduceIte,eq,commitReports,len,Nat.add_zero]
    unfold commit
    simp only [Bool.false_eq_true,↓reduceIte]
    split <;> exact ⟨rfl,rfl⟩
  · have reports := (veto_recount m (some c) a fault).2.2.2.2.2.1
    dsimp only
    constructor
    · simp [mixed,fault,eq,suffixDraft]
    · rw [reports,eq,List.length_append,len,stage_budget,ite_eq_left a.authorized,
        ite_eq_right (by simp [stage,a.authorized,reuseSlot])]
      rfl

theorem mixed_installed (m : Mode) (old : Option Cache) (safe : Safe old) (a : Entry) :
    let o := mixed m old a
    o.published = [recount a.window] ∧ ∃ s, o.next = some (snapshot a.window s) := by
  cases fault : a.window.last.veto
  · obtain ⟨t,h⟩ := (draftGood m old safe a.window a.authorized).1
    simp only [mixed,fault,commit,Bool.false_eq_true,↓reduceIte,h]
    exact ⟨rfl,t,rfl⟩
  · obtain ⟨_,_,_,eq,out,_⟩ := veto_recount m old a fault
    dsimp only
    rw [eq]
    exact ⟨out,staged .pair none initial a.window a.authorized⟩

theorem mixed_resources (m : Mode) (old : Option Cache) (safe : Safe old) (a : Entry) :
    let rs := (mixed m old a).reports
    rs.length ≤ 16 ∧ Schedule.words rs ≤ 32 ∧
    checks rs ≤ if a.window.last.checkCredit then 1 else 0 := by
  have bound (rs : List Report) : Schedule.words rs ≤ 2 * rs.length := by
    induction rs with
    | nil => exact Nat.le_refl 0
    | cons r rs ih =>
      simp only [Schedule.words,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      rw [Report.block]
      cases r.result.isSome <;> cases r.next.ready <;> simp <;> omega
  suffices (mixed m old a).reports.length ≤ 16 ∧ checks (mixed m old a).reports ≤
      if a.window.last.checkCredit then 1 else 0 from
    ⟨this.1,Nat.le_trans (bound _) (Nat.mul_le_mul_left 2 this.1),this.2⟩
  obtain ⟨_,len,cap⟩ := draftGood m old safe a.window a.authorized
  cases fault : a.window.last.veto
  · simp only [mixed,fault,Bool.false_eq_true,↓reduceIte,commitReports]
    exact ⟨Nat.le_trans len (by decide),cap⟩
  · obtain ⟨_,_,_,_,_,rs,_⟩ := veto_recount m old a fault
    have retryLen := (baseGood .pair none initial a.window a.authorized).2.1
    have noCheck : checks (stage .pair none a.window).reports = 0 := by
      have h := validation_budget .pair none a.window
      rw [(retry_exactly_once .pair none a.window a.authorized fault).2.2.1] at h
      simp only [checks,List.filter_append,List.length_append] at h ⊢
      split at h <;> omega
    have add (x y : List Report) : checks (x ++ y) = checks x + checks y := by simp [checks]
    rw [rs,List.length_append,add,noCheck,Nat.add_zero]
    exact ⟨Nat.add_le_add len retryLen,cap⟩

end AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride

namespace AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair

/-- The slot belongs to this FIFO's last accepted occurrence, even if both
streams use identical keys and samples. No caller-supplied seeds. -/
def Seeded (bank : Table) (s : System) : Prop :=
  ∀ t c, c ∈ (s.line t).cache → ∃ i sel, (s.line t).cursor = i + 1 ∧
    c = Rolling.snapshot (bank t i).window sel

theorem mixed_initial (bank : Table) : Inv {} (fun _ => 0) ∧ Seeded bank {} := by
  refine ⟨initial,?_⟩
  intro t
  cases t <;> simp [System.line]

theorem suspend_local (s : System) (t : Bool) :
    (suspend s t).line t = { s.line t with cache := none } ∧
    (suspend s t).line (!t) = s.line (!t) ∧ (suspend s t).active = s.active := by
  cases t <;> exact ⟨rfl,rfl,rfl⟩

theorem mixed_pause (bank : Table) (m : Mode) (s : System) :
    mixedTick bank m s (.work .pause) = (s,none) := rfl

theorem mixed_isolation (bank : Table) (m : Mode) (s : System) (t : Bool) :
    let r := mixedWindow bank m s t
    r.1.line (!t) = s.line (!t) ∧
    (r.1.line t).cursor = (s.line t).cursor + 1 ∧
    (r.1.line t).cache = r.2.result.next := by
  cases t <;> exact ⟨rfl,rfl,rfl⟩

private theorem replaceSlots {s u : System} {g : Counters} (h : Inv s g)
    (active : u.active = s.active)
    (same : ∀ t, (u.line t).cursor = (s.line t).cursor ∧
      (u.line t).released = (s.line t).released)
    (safe : ∀ t, Rolling.Safe (u.line t).cache) : Inv u g := by
  refine ⟨active.symm ▸ h.aligned,h.bound,?_,?_,?_,safe⟩
  · intro t e
    apply h.empty t
    simpa only [Line.depth,(same t).1,(same t).2] using e
  · intro t
    rw [(same t).1,(same t).2]
    exact h.cursors t
  · intro t
    rw [(same t).2]
    exact h.capacity t

private def MixedStep (bank : Table) (s : System) (g : Counters)
    (r : System × Option Publication) : Prop :=
  Seeded bank r.1 ∧ (∀ t, (s.line t).released ≤ (r.1.line t).released) ∧
  match r.2 with
  | none => Inv r.1 g ∧ ord r.1 = ord s
  | some e => Inv r.1 (observeWait g e) ∧ ord r.1 = bump (ord s) e.job ∧
    Correct bank (ord s) g e ∧ e.contested = decide (0 < (s.line (!e.job)).depth) ∧
    Rolling.checks e.result.reports ≤ if (bank e.job e.ordinal).window.last.checkCredit then 1 else 0

private theorem mixedService (bank : Table) (m : Mode) {s : System} {g : Counters}
    (h : Inv s g) (seeds : Seeded bank s) (t : Bool) (chosen : pick s = t)
    (ready : (s.line t).depth ≠ 0) :
    let r := mixedWindow bank m s t
    MixedStep bank s g (r.1,some r.2) := by
  -- Compare one scheduling step only. The reference executor is ghost work.
  obtain ⟨inv,audit⟩ := local_refines_global bank .fair [.poll] h
  simp only [Schedule.Resume.Fair.run,tick,chosen,ite_eq_right ready,Option.toList_some,List.append_nil,
    List.foldl_cons,List.foldl_nil,Audit] at inv audit
  obtain ⟨⟨idx,lt,wait,limit,_⟩,inc⟩ := audit
  let a := bank t (s.line t).cursor
  let r := mixedWindow bank m s t
  obtain ⟨pub,sel,next⟩ := Rolling.Stride.mixed_installed m _ (h.safe t) a
  obtain ⟨nr,nw,nc⟩ := Rolling.Stride.mixed_resources m _ (h.safe t) a
  obtain ⟨other,cursor,slot⟩ := mixed_isolation bank m s t
  have seed : Seeded bank r.1 := by
    intro u c mem
    by_cases e : u = t
    · subst u
      rw [slot] at mem
      change c ∈ (Stride.mixed m (s.line t).cache a).next at mem
      rw [next] at mem
      exact ⟨_,sel,cursor,(Option.mem_some_iff.mp mem).symm⟩
    · have eq : u = !t := by cases u <;> cases t <;> simp at e ⊢
      rw [eq,other] at mem ⊢
      exact seeds _ c mem
  have safe (u : Bool) : Rolling.Safe (r.1.line u).cache := by
    intro c mem
    obtain ⟨i,z,_,eq⟩ := seed u c mem
    exact ⟨_,z,eq⟩
  have same (u : Bool) :
      (r.1.line u).cursor = ((serveWindow bank .fair s t).1.line u).cursor ∧
      (r.1.line u).released = ((serveWindow bank .fair s t).1.line u).released := by
    cases u <;> cases t <;> exact ⟨rfl,rfl⟩
  refine ⟨seed,?_,replaceSlots inv rfl same safe,?_,⟨idx,lt,wait,limit,pub,nr,nw⟩,rfl,nc⟩
  · intro u
    cases u <;> cases t <;> exact Nat.le_refl _
  · exact Eq.trans (funext fun u => (same u).1) inc

private theorem mixedStep (bank : Table) (m : Mode) {s : System} {g : Counters}
    (h : Inv s g) (seeds : Seeded bank s) (c : MixedAction) :
    MixedStep bank s g (mixedTick bank m s c) := by
  cases c with
  | suspend t =>
    have same (u : Bool) : ((suspend s t).line u).cursor = (s.line u).cursor ∧
        ((suspend s t).line u).released = (s.line u).released := by
      cases u <;> cases t <;> exact ⟨rfl,rfl⟩
    refine ⟨?_,fun u => Nat.le_of_eq (same u).2.symm,
      replaceSlots h (suspend_local s t).2.2 same ?_, funext fun u => (same u).1⟩
    · intro u c mem
      cases u <;> cases t <;> first | contradiction | exact seeds false c mem | exact seeds true c mem
    · intro u
      cases u <;> cases t <;> first | exact Rolling.initial | exact h.safe false | exact h.safe true
  | work a =>
    cases a with
    | pause => exact ⟨seeds,fun _ => Nat.le_refl _,h,rfl⟩
    | arrive t =>
      obtain ⟨inv,eq⟩ := local_refines_global bank .fair [.arrive t] h
      refine ⟨?_,?_,inv,eq⟩
      · change Seeded bank (release s t)
        dsimp only [release]
        split
        · intro u c mem
          cases t <;> cases u <;> first | exact seeds false c mem | exact seeds true c mem
        · exact seeds
      · intro u
        change _ ≤ ((release s t).line u).released
        dsimp only [release]
        split
        · cases t <;> cases u <;> first | exact Nat.le_refl _ | exact Nat.le_succ _
        · exact Nat.le_refl _
    | poll =>
      simp only [mixedTick]
      split
      · exact ⟨seeds,fun _ => Nat.le_refl _,h,rfl⟩
      · exact mixedService bank m h seeds _ rfl ‹_›

theorem mixed_refines_global (bank : Table) (m : Mode) (cs : List MixedAction)
    {s : System} {g : Counters} (h : Inv s g) (seeds : Seeded bank s) :
    let r := mixedRun bank m s cs
    Seeded bank r.1 ∧ Inv r.1 (r.2.foldl observeWait g) ∧
    Audit bank (ord r.1) (ord s) g r.2 ∧
    ∀ e ∈ r.2, Rolling.checks e.result.reports ≤
      if (bank e.job e.ordinal).window.last.checkCredit then 1 else 0 := by
  induction cs generalizing s g with
  | nil => exact ⟨seeds,h,rfl,by simp [mixedRun]⟩
  | cons c cs ih =>
    obtain ⟨next,_,step⟩ := mixedStep bank m h seeds c
    dsimp only [mixedRun]
    cases he : (mixedTick bank m s c).2 with
    | none =>
      rw [he] at step
      obtain ⟨inv,eq⟩ := step
      rw [← eq]
      exact ih inv next
    | some e =>
      rw [he] at step
      obtain ⟨inv,eq,ok,_,cap⟩ := step
      obtain ⟨last,tail,audit,caps⟩ := ih inv next
      rw [eq] at audit
      refine ⟨last,tail,⟨ok,audit⟩,?_⟩
      intro p mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact cap
      · exact caps p rest

theorem mixed_budget (bank : Table) (m : Mode) (cs : List MixedAction) :
    let r := mixedRun bank m {} cs
    r.2.length = r.1.a.cursor + r.1.b.cursor ∧ r.2.length ≤ 32 := by
  have count (last i g : Counters) (es : List Publication) (h : Audit bank last i g es) :
      i false + i true + es.length = last false + last true := by
    induction es generalizing i g with
    | nil =>
      change last = i at h
      simp [h]
    | cons e es ih =>
      rw [Audit] at h
      have tail := ih _ _ h.2
      cases job : e.job <;> simp [bump,job] at tail <;> simp only [List.length_cons] <;> omega
  obtain ⟨_,inv,audit,_⟩ := mixed_refines_global bank m cs initial (mixed_initial bank).2
  have eq := count _ _ _ _ audit
  simp only [ord,System.line,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at eq
  refine ⟨eq,?_⟩
  rw [eq]
  exact Nat.add_le_add (Nat.le_trans (inv.cursors false) (inv.capacity false))
    (Nat.le_trans (inv.cursors true) (inv.capacity true))

/-- A suspension cannot erase debt for a ready but unserved FIFO head. -/
theorem mixed_wait (bank : Table) (m : Mode) (cs : List MixedAction)
    {s : System} {g : Counters} (h : Inv s g) (seeds : Seeded bank s)
    (t : Bool) (ready : 0 < (s.line t).depth)
    (miss : ∀ e ∈ (mixedRun bank m s cs).2, e.job ≠ t) :
    g t + (mixedRun bank m s cs).2.length ≤ 2 := by
  induction cs generalizing s g with
  | nil => exact h.bound t
  | cons c cs ih =>
    obtain ⟨next,rel,step⟩ := mixedStep bank m h seeds c
    have still (eq : ord (mixedTick bank m s c).1 t = ord s t) :
        0 < ((mixedTick bank m s c).1.line t).depth := by
      have := rel t
      unfold ord at eq
      unfold Line.depth at ready ⊢
      omega
    dsimp only [mixedRun] at miss ⊢
    cases he : (mixedTick bank m s c).2 with
    | none =>
      rw [he] at step miss
      obtain ⟨inv,eq⟩ := step
      exact ih inv next (still (congrFun eq t)) miss
    | some e =>
      rw [he] at step miss
      obtain ⟨inv,eq,_,contested,_⟩ := step
      simp only [Option.toList_some,List.cons_append,List.nil_append,List.mem_cons,
        List.length_cons] at miss ⊢
      have ne := Ne.symm (miss e (Or.inl rfl))
      have same := congrFun eq t
      simp only [bump,ite_eq_right ne] at same
      have bound := ih inv next (still same) (fun p hp => miss p (Or.inr hp))
      have peer : (!e.job) = t := by cases t <;> cases j : e.job <;> simp [j] at ne ⊢
      rw [peer,decide_eq_true ready] at contested
      simp only [observeWait,mark,ite_eq_right ne,contested,↓reduceIte] at bound
      omega

theorem mixed_wait_two (bank : Table) (m : Mode) :
    let s := (mixedRun bank m {} [.work (.arrive false),.work (.arrive false),
      .work (.arrive false),.work .poll,.work (.arrive true)]).1
    0 < s.b.depth ∧
    ((mixedRun bank m s [.work .poll,.suspend false,.work .pause,.work .poll]).2.map
      fun e => (e.job,e.waited)) = [(false,1),(false,2)] := by
  simp [mixedRun,mixedTick,suspend,release,pick,mixedWindow,System.line,System.put,
    Line.depth,plan,grant]

end AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair
