import AxiomLang.RecompileRV64PredicateLifecycle
import AxiomProofs.RecompileRV64PredicateStaged

open Recompile.RV64.Predicate.CountReplay.Learning
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged.Lifecycle
open Recompile.RV64.Adaptive (original target trace State step)
open Recompile.RV64.Adaptive.Rolling (Cache Mode stage call seed Window Sample)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open AxiomProofs.Recompile.RV64.Adaptive.Rolling
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged.Lifecycle

def Valid (b : Bank) : Prop :=
  ∀ j, Safe (b.slots j) ∧ ∀ c ∈ b.slots j, c.selector.ready = true

theorem controls (b : Bank) :
    boundary 12 b = (.paused,.disabled) ∧
    boundary 14 .paused = (.paused,.rejected) ∧
    boundary 16 .paused = (empty,.restored) ∧
    (∀ j c, save .paused j c = .paused) ∧
    (∀ j, empty.slots j = none) := by
  exact ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem confirmed (b : Bank) (inject : Bool)
    (h : (activate b inject).2 = .restored) :
    b = .paused ∧ inject = false ∧ (activate b inject).1 = empty ∧
    ∃ p f k, Meets p f false original 2 k ∧ Meets p f false target 1 k := by
  cases b with
  | active => contradiction
  | paused =>
    cases inject
    · have ok : Recompile.RV64.recompile original false 2 = some (target,1) := by decide +kernel
      obtain ⟨p,f,k,_,_,_,src,dst,_⟩ := recompile_sound ok
      exact ⟨rfl,rfl,rfl,p,f,k,src,dst⟩
    · contradiction

private theorem cleared : Valid empty ∧ Valid .paused := by
  simp [Valid,empty,Bank.slots,initial]

private theorem managed (n : Nat) (b : Bank) (h : Valid b) : Valid (boundary n b).1 := by
  unfold boundary
  split
  · exact cleared.2
  split
  · cases b
    · exact h
    · exact cleared.2
  split
  · cases b
    · exact h
    · exact cleared.1
  exact h

/-- Every retained seed at the job being served is the complete current
snapshot, even if a previous window had the same count. -/
theorem fresh (b : Bank) (h : Valid b) (j : Bool) (x : Trial) :
    let a := attempt b.mode (b.slots j) x
    ∀ c ∈ a.install, ∀ z ∈ (save b j c).slots j,
      z = c ∧ z = snapshot x.entry.window z.selector ∧ z.selector.ready = true := by
  intro a c hc z hz
  obtain ⟨t,e⟩ := (attempt_exact b.mode _ (h j).1 x).2.2.2.2 c hc
  cases b with
  | paused => simp [save,Bank.slots] at hz
  | active s =>
    simp only [save,Bank.slots,ite_true] at hz
    split at hz
    · cases Option.some.inj hz
      exact ⟨rfl,by rw [e]; rfl,by assumption⟩
    · contradiction

theorem reseed (s : Slots) (j : Bool) (x : Trial) (h : s j = none) :
    let a := attempt (Bank.active s).mode ((Bank.active s).slots j) x
    a.shifted = 0 ∧ a.reports.length ≥ 8 := by
  have len := stage_budget .rolling none x.entry.window
  have no : (Recompile.RV64.Adaptive.Rolling.stage .rolling none x.entry.window).slid = false := by
    simp [Recompile.RV64.Adaptive.Rolling.stage,x.entry.authorized,
      Recompile.RV64.Adaptive.Rolling.reuseSlot]
  rw [x.entry.authorized,no] at len
  simp only [Bank.mode,Bank.slots,h,attempt,Recompile.RV64.Adaptive.Rolling.Stride.mixedDraft,no]
  split <;> simp_all

theorem preserved (n : Nat) (b : Bank) (h : Valid b) (j : Bool) (x : Trial) :
    Valid (finish n b j (attempt b.mode (b.slots j) x)).after := by
  unfold finish
  split
  · exact h
  next c hc =>
    apply managed
    intro k
    by_cases eq : j = k
    · subst k
      have f := fresh b h j x c hc
      exact ⟨fun z hz => ⟨_,_,(f z hz).2.1⟩,fun z hz => (f z hz).2.2⟩
    · cases b <;> simpa [save,Bank.slots,eq] using h k

theorem terminal (n : Nat) (b : Bank) (h : Valid b) (j : Bool) (x : Trial)
    (bad : ¬pass x) (again : observed x.entry.window x.second ≠ recount x.entry.window) :
    let a := attempt b.mode (b.slots j) x
    a.install = none ∧ finish n b j a = ⟨b.mode,b,.idle⟩ := by
  have e := (attempt_exact b.mode _ (h j).1 x).2.2.2.1
  simp only [ite_eq_right bad,ite_eq_right again] at e
  simp [finish,e]

def Agrees (r : Result) (f : Receipt) : Prop :=
  r.receipt.log.trace = f.log.trace ∧ r.receipt.tickets = f.tickets ∧
  r.receipt.log.failed = f.log.failed ∧ r.audit.length = f.tickets.length ∧
  (∀ u ∈ r.audit, Valid u.after) ∧
  (∀ e ∈ r.receipt.log.events, e.2.reports.length ≤ 16 ∧
    Recompile.RV64.Adaptive.Schedule.words e.2.reports ≤ 32 ∧ checks e.2.reports ≤ 1)

private theorem advance (s : Slots) (h : ∀ k, Safe (s k)) (m : Mode) (j : Bool)
    (x : Trial) (c : Cache) (e : (attempt m (s j) x).install = some c) :
    ∀ k, Safe (replace s j c k) := by
  intro k
  by_cases eq : j = k
  · obtain ⟨t,ht⟩ := (attempt_exact m _ (h j) x).2.2.2.2 c e
    simp only [replace,eq,ite_true]
    intro z hz
    cases Option.some.inj hz
    exact ⟨_,t,ht⟩
  · simpa [replace,eq] using h k

/-- Lockstep with the existing staged driver, for any independent fixed
comparison policy. Neither management nor a retry consumes a new ticket. -/
theorem lockstep (m : Modes) (n : Nat) (s : Progress) (b : Bank) (slots : Slots)
    (hb : Valid b) (hs : ∀ k, Safe (slots k)) (xs ys : List Trial) :
    Agrees (runQueue n s b xs ys) (drive policy m n s slots xs ys) := by
  induction n generalizing s b slots xs ys with
  | zero => simp [Agrees,runQueue,drive,stop,Log.trace]
  | succ n ih =>
    cases e : issue policy s with
    | mk t next =>
      cases p : pop t.job xs ys with
      | none => simp [Agrees,runQueue,drive,e,p,stop,Log.trace]
      | some v =>
        obtain ⟨x,us,vs⟩ := v
        let j := t.job
        let a := attempt b.mode (b.slots j) x
        let f := attempt (m j) (slots j) x
        let u := finish (s.a+s.b+1) b j a
        have same : mark (some a) = mark (some f) :=
          (attempt_exact b.mode _ (hb j).1 x).1.trans (attempt_exact (m j) _ (hs j) x).1.symm
        have valid : Valid u.after := preserved _ _ hb j x
        obtain ⟨len,words,check,_⟩ := resources b.mode _ (hb j).1 x
        have cap : a.reports.length ≤ 16 ∧ Recompile.RV64.Adaptive.Schedule.words a.reports ≤ 32 ∧
            checks a.reports ≤ 1 := ⟨len,words,Nat.le_trans check (by split <;> decide)⟩
        simp only [runQueue,drive,e,p]
        cases ha : a.install <;> cases hf : f.install
        · simp only [Agrees,record,stop,Log.trace,List.map_cons,List.forall_mem_cons]
          exact ⟨by rw [same],trivial,trivial,rfl,⟨valid,by simp⟩,cap,by simp⟩
        · simp [mark,ha,hf] at same
        · simp [mark,ha,hf] at same
        · next c d =>
          have tail := ih next u.after (replace slots j d) valid (advance slots hs (m j) j x d hf) us vs
          simp only [Agrees,Log.trace] at tail
          obtain ⟨tr,ts,fail,size,good,limits⟩ := tail
          simp only [Agrees,record,Log.trace,List.map_cons,List.forall_mem_cons]
          exact ⟨by rw [same,tr],congrArg (List.cons t) ts,fail,congrArg Nat.succ size,
            ⟨valid,good⟩,cap,limits⟩

theorem simulation (m : Modes) (w : Prepared) :
    Agrees (Lifecycle.execute w) (service policy m w) :=
  lockstep m 32 {} empty _ cleared.1 (fun _ => initial) _ _

theorem denial (old : Scores) (q : Request) :
    replayLifecycle old q = (old,none) ↔ prepare q = none := by
  cases h : prepare q <;> simp [replayLifecycle,h]

theorem publication (old : Scores) {q : Request} {w : Prepared} (h : prepare q = some w) :
    let r := (Lifecycle.execute w).receipt
    replayLifecycle old q =
      (if failure (grants policy w) = none then w.candidate else old,some (Lifecycle.execute w)) ∧
    r.log.trace = (reached (grants policy w)).map (fun (j,x) => (j,expected x)) ∧
    r.tickets = (route policy).take r.log.trace.length ∧
    audit 0 0 0 0 r.committed = true ∧ r.tickets.length ≤ 32 := by
  let m := modes .rolling .rolling
  obtain ⟨tr,ts,f,_⟩ := simulation m w
  obtain ⟨_,t,e,_⟩ := Staged.simulation policy m w
  obtain ⟨_,len,wait,done⟩ := guarded policy m h
  have same : (Lifecycle.execute w).receipt.complete = (service policy m w).complete := by
    rw [Receipt.complete,Receipt.complete,f,ts]
  have keep : (Lifecycle.execute w).receipt.committed = (service policy m w).committed := by
    rw [Receipt.committed,Receipt.committed,f,ts]
  refine ⟨by simp only [replayLifecycle,h,same,done],tr.trans e,?_,by rw [keep]; exact wait,by rw [ts]; exact len⟩
  rw [ts,tr,t]

private theorem job_marks (r : Log) (j : Bool) :
    (r.job j).rows.map mark = r.trace.filterMap (fun e => if e.1 = j then some e.2 else none) := by
  simp only [Log.job,Log.trace,List.map_filterMap,List.filterMap_map]
  apply congrArg (fun f => r.events.filterMap f)
  funext e
  by_cases h : e.1 = j <;> simp [h]

private theorem cost_bound (r : Run)
    (h : ∀ a, some a ∈ r.rows → a.reports.length ≤ 16 ∧
      Recompile.RV64.Adaptive.Schedule.words a.reports ≤ 32 ∧ checks a.reports ≤ 1) :
    (calls r).length ≤ 16 * r.rows.length ∧
    Recompile.RV64.Adaptive.Schedule.words (calls r) ≤ 32 * r.rows.length ∧
    checks (calls r) ≤ r.rows.length := by
  obtain ⟨s,f,rows⟩ := r
  induction rows with
  | nil => simp [calls,Recompile.RV64.Adaptive.Schedule.words,checks]
  | cons a rows ih =>
    have tail := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases a with
    | none =>
      simp [calls] at tail ⊢
      omega
    | some u =>
      have cap := h u List.mem_cons_self
      simp [calls,Recompile.RV64.Adaptive.Schedule.words,checks] at tail cap ⊢
      omega

theorem job_bounds {q : Request} {w : Prepared} (h : prepare q = some w) (j : Bool) :
    let r := (Lifecycle.execute w).receipt.log.job j
    r.rows.length ≤ 16 ∧ (calls r).length ≤ 256 ∧ checks (calls r) ≤ 16 ∧
    Recompile.RV64.Adaptive.Schedule.words (calls r) ≤ 512 ∧
    Recompile.RV64.Adaptive.Schedule.words (calls r) ≤ (batchOf q j).bodyBudget.toNat := by
  let m := modes .rolling .rolling
  obtain ⟨tr,_,_,_,_,lim⟩ := simulation m w
  have rows := (job_prefix policy m h j).2.2.2.1
  have same := congrArg List.length ((job_marks (Lifecycle.execute w).receipt.log j).trans
    (by rw [tr,← job_marks]))
  simp only [List.length_map] at same
  have reserve := (admission_iff _ _ _).mp ((binding policy h).1 j)
  have amount : (queue j (grants policy w)).length = 16 := by
    obtain ⟨_,ord,_⟩ := binding policy h
    obtain ⟨l,r,_⟩ := schedule policy
    have count : ∀ gs : List Grant, (queue j gs).length =
        (gs.map Prod.fst).countP (· == j) := by
      intro gs
      induction gs with
      | nil => rfl
      | cons g gs ih => by_cases e : g.1 = j <;> simp [queue,e] at ih ⊢ <;> exact ih
    rw [count,ord,List.countP_map]
    cases j <;> simpa [Function.comp_def] using (by first | exact r | exact l)
  have budget := reserve.2.2.2.2.1
  obtain ⟨len,words,c⟩ := cost_bound ((Lifecycle.execute w).receipt.log.job j) (by
    intro a ha
    obtain ⟨⟨k,u⟩,mem,eq⟩ := List.mem_filterMap.mp ha
    simp at eq
    obtain ⟨_,rfl⟩ := eq
    exact lim _ mem)
  dsimp only
  omega

/-- The publication clock alone determines the policy and control log.
A terminal row records no management event, even on a boundary ticket. -/
def modeAt (n : Nat) : Mode := if 12 ≤ n ∧ n < 16 then .compact else .rolling

def eventAt (n : Nat) : Lifecycle.Event :=
  if n = 12 then .disabled else if n = 14 then .rejected else if n = 16 then .restored else .idle

private theorem clock_step (n : Nat) (b : Bank) (h : b.mode = modeAt n) (j : Bool) (c : Cache) :
    let z := boundary (n+1) (save b j c)
    z.1.mode = modeAt (n+1) ∧ z.2 = eventAt (n+1) := by
  cases b <;> simp only [modeAt,Bank.mode] at h <;> split at h <;> try contradiction
  all_goals
    simp only [boundary,eventAt,modeAt,save]
    repeat
      first | exact ⟨rfl,rfl⟩ | omega | split

def chronology : Nat → List (Bool × Attempt) → List (Mode × Lifecycle.Event × Mode)
  | _, [] => []
  | n, (_,a) :: xs =>
    match a.install with
    | none => [(modeAt n,.idle,modeAt n)]
    | some _ => (modeAt n,eventAt (n+1),modeAt (n+1)) :: chronology (n+1) xs

theorem clock (n : Nat) (s : Progress) (b : Bank) (xs ys : List Trial)
    (h : b.mode = modeAt (s.a+s.b)) :
    let r := runQueue n s b xs ys
    r.audit.map (fun u => (u.mode,u.event,u.after.mode)) =
      chronology (s.a+s.b) r.receipt.log.events := by
  induction n generalizing s b xs ys with
  | zero => rfl
  | succ n ih =>
    cases e : issue policy s with
    | mk t next =>
      have tick : next.a + next.b = s.a+s.b+1 := by
        rw [← show (issue policy s).2 = next by rw [e]]
        simp only [issue]
        split <;> omega
      cases p : pop t.job xs ys with
      | none => simp [runQueue,e,p,stop,chronology]
      | some v =>
        obtain ⟨x,us,vs⟩ := v
        cases ha : (attempt b.mode (b.slots t.job) x).install with
        | none => simp only [runQueue,e,p,ha,record,stop,finish,chronology,List.map_cons,List.map_nil]; rw [h]
        | some c =>
          let z := boundary (s.a+s.b+1) (save b t.job c)
          obtain ⟨mode,event⟩ := clock_step _ b h t.job c
          have tail := ih next z.1 us vs (by rw [tick]; exact mode)
          rw [tick] at tail
          simp only [runQueue,e,p,ha,record,finish,chronology,List.map_cons]
          rw [List.cons.injEq]
          exact ⟨by rw [mode,event,h],tail⟩

theorem break_even (t : Tariff) (extra : Nat) (q : Request) (w : Prepared) (fixed : Modes) :
    let r := Lifecycle.execute w
    let f := service policy fixed w
    r.receipt.log.trace = f.log.trace ∧ r.receipt.committed = f.committed ∧
    (extra + bill t q r < price t policy q fixed f ↔
     extra + (r.audit.map (premium t)).sum + t.trainPair +
       (if r.receipt.complete then t.publishPair else 0) +
       scansBoth t (modes .compact .compact) r.receipt.log < scansBoth t fixed f.log) := by
  obtain ⟨same,tickets,failed,_⟩ := simulation fixed w
  have committed : (Lifecycle.execute w).receipt.committed = (service policy fixed w).committed := by
    rw [Receipt.committed,Receipt.committed,tickets,failed]
  refine ⟨same,committed,?_⟩
  have rates (m : Mode) (r : Run) :
      scans { t.base.rates with dispatch := 2 } m r = scans t.base.rates m r := by
    unfold scans
    apply congrArg (fun f => (r.rows.map f).sum)
    funext row
    cases row <;> rfl
  simp only [bill,price,tickets,committed,units,scansBoth,total,rates,job_marks,same]
  omega

private theorem no_credit (w : Window) (credit : w.last.checkCredit = false)
    (pair : Bool) (s : State) (hs : s.ready = false) (xs : List Sample) :
    ∀ r ∈ trace s (xs.map (call w.last pair)), r.next.ready = false := by
  induction xs generalizing s with
  | nil => simp [trace]
  | cons x xs ih =>
    have cold : (step s (call w.last pair x)).next.ready = false := by
      cases e : (step s (call w.last pair x)).next.ready
      · rfl
      · have hot := (Adaptive.check_budget s (call w.last pair x) credit).2 e
        rw [hs] at hot
        contradiction
    rw [List.map_cons,trace,List.forall_mem_cons]
    exact ⟨cold,ih _ cold⟩

private theorem stage_credit (w : Window) (m : Mode) (c : Cache)
    (ok : (stage m none w).candidate = some c) (ready : c.selector.ready = true) :
    w.last.checkCredit = true := by
  cases credit : w.last.checkCredit with
  | true => rfl
  | false =>
    unfold stage at ok
    split at ok
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨r,last,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj eq
      have cold : (seed m none).ready = false := by cases m <;> rfl
      have h := no_credit w credit _ _ cold _ r (List.mem_of_getLast? last)
      exact absurd ready (by simp [h])
    · contradiction

/-- A retained seed from an empty slot needs real credit and a check on
the first sample of this very window. The diagnostic grants no credit. -/
theorem checked_seed (x : Trial) (bound : Bound x) (c : Cache)
    (ok : (attempt .rolling none x).install = some c) (ready : c.selector.ready = true) :
    x.entry.window.last.checkCredit = true ∧ checks (attempt .rolling none x).reports = 1 := by
  have eq := (attempt_exact .rolling none initial x).2.2.2.1
  rw [eq] at ok
  have credit : x.entry.window.last.checkCredit = true := by
    split at ok
    · exact stage_credit _ .rolling _ ok ready
    · split at ok
      · exact stage_credit _ .pair _ ok ready
      · contradiction
  refine ⟨credit,?_⟩
  have cap := (resources .rolling none initial x).2.2.1
  rw [credit,ite_eq_left rfl] at cap
  apply Nat.le_antisymm cap
  let w := x.entry.window
  have first (v : Sample) : (step .warm (call w.last false v)).work = .check :=
    (Adaptive.progress (call w.last false v)
      ((Adaptive.eligible_iff (call w.last false v)).mpr bound) rfl credit).2.2.1
  have pos : 1 ≤ checks (stage .rolling none w).reports := by
    have valid : Recompile.RV64.Adaptive.valid w.last = true := x.entry.authorized
    simp only [stage,valid,ite_true]
    change 1 ≤ checks (trace .warm (w.samples.map (call w.last false)))
    obtain ⟨v,vs,h⟩ := List.exists_cons_of_ne_nil
      (show w.samples ≠ [] by simp [Window.samples])
    rw [h,List.map_cons,trace]
    simp [checks,first]
  simp only [attempt,Recompile.RV64.Adaptive.Rolling.Stride.mixedDraft]
  by_cases test : (disturb (stage .rolling none x.entry.window).candidate x.first).map Cache.count =
      some (signedCount x.entry.window) ∧ x.entry.window.last.veto = false <;> simp only [test,↓reduceIte]
  · exact pos
  · simp only [checks,List.filter_append,List.length_append]
    exact Nat.le_trans pos (Nat.le_add_right ..)

end AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged.Lifecycle
