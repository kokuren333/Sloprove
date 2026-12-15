import AxiomLang.RecompileRV64PredicateStaged
import AxiomProofs.RecompileRV64PredicateInterleave

open Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Predicate.CountReplay.Learning
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open AxiomProofs.Recompile.RV64.Adaptive.Rolling
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged

/-- Uninterrupted schedule for comparison only. The executor issues one
ticket at a time and does not construct this list. -/
def path (p : Policy) : Nat → Progress → List Ticket
  | 0, _ => []
  | n+1, s => (issue p s).1 :: path p n (issue p s).2

def route (p : Policy) := path p 32 {}

private theorem path_length (p : Policy) (n : Nat) (s : Progress) : (path p n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [path,ih]

/-- Independent global waits. Count every peer publication from the
instant of readiness, with no reset at dispatch boundaries. -/
def audit : Nat → Nat → Nat → Nat → List Ticket → Bool
  | _, _, _, _, [] => true
  | a, b, wa, wb, t :: ts =>
    let n := a + b
    let ra := decide (a < 8 ∨ (12 ≤ n ∧ a < 16))
    let rb := decide ((5 ≤ n ∧ b < 4) ∨ (12 ≤ n ∧ b < 12) ∨ (28 ≤ n ∧ b < 16))
    let x := if t.job && ra then wa+1 else 0
    let y := if !t.job && rb then wb+1 else 0
    (if t.job then rb else ra) && t.ordinal == (if t.job then b else a) &&
      t.waited == max x y && t.waited ≤ 2 && [0,1,2,4].contains t.tag &&
      audit (if t.job then a else a+1) (if t.job then b+1 else b) x y ts

theorem schedule (p : Policy) :
    (route p).countP (·.job) = 16 ∧ (route p).countP (!·.job) = 16 ∧
    audit 0 0 0 0 (route p) = true := by
  rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

def fill : List Ticket → List Trial → List Trial → List Grant
  | [], _, _ => []
  | t :: ts, a, b =>
    match pop t.job a b with
    | none => []
    | some (x,xs,ys) => (t.job,x) :: fill ts xs ys

def grants (p : Policy) (w : Prepared) := fill (route p) w.left w.right

private theorem fifo (ts : List Ticket) (a b : List Trial)
    (ha : ts.countP (!·.job) = a.length) (hb : ts.countP (·.job) = b.length) :
    queue false (fill ts a b) = a ∧ queue true (fill ts a b) = b ∧
    (fill ts a b).map Prod.fst = ts.map Ticket.job := by
  induction ts generalizing a b with
  | nil => cases a <;> cases b <;> simp [fill,queue] at *
  | cons t ts ih =>
    cases j : t.job
    · cases a with
      | nil => simp [j] at ha
      | cons x xs =>
        simp [j] at ha hb
        obtain ⟨l,r,e⟩ := ih xs b ha hb
        simp [fill,j,pop,queue] at l r ⊢
        exact ⟨l,r,e⟩
    · cases b with
      | nil => simp [j] at hb
      | cons y ys =>
        simp [j] at ha hb
        obtain ⟨l,r,e⟩ := ih a ys ha hb
        simp [fill,j,pop,queue] at l r ⊢
        exact ⟨l,r,e⟩

private theorem simulate (p : Policy) (m : Modes) (n : Nat) (s : Progress) (slots : Slots)
    (a b : List Trial) :
    let r := drive p m n s slots a b
    r.log = serve m slots (fill (path p n s) a b) ∧
    r.tickets = (path p n s).take r.log.events.length := by
  induction n generalizing s slots a b with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases e : issue p s with
    | mk t next =>
      cases h : pop t.job a b with
      | none => simp [drive,path,fill,e,h,serve]
      | some v =>
        obtain ⟨x,xs,ys⟩ := v
        cases f : (attempt (m t.job) (slots t.job) x).install with
        | none => simp [drive,path,fill,e,h,serve,f]
        | some c =>
          obtain ⟨l,r⟩ := ih next (replace slots t.job c) xs ys
          simp only [drive,path,fill,e,h,serve,f,List.length_cons,List.take_succ_cons]
          exact ⟨by rw [l],congrArg (List.cons t) r⟩

theorem admission (q : Request) (w : Prepared) :
    prepare q = some w ↔ preparePair q = some w ∧ w.left.length = 16 ∧ w.right.length = 16 := by
  cases h : preparePair q with
  | none => simp [prepare,h]
  | some v =>
    by_cases ok : v.left.length = 16 ∧ v.right.length = 16
    · simp [prepare,h,guard,ok]; rintro rfl; exact ok
    · simp [prepare,h,guard,ok,Alternative.failure]; rintro rfl; exact fun a b => ok ⟨a,b⟩

theorem binding (p : Policy) {q : Request} {w : Prepared} (h : prepare q = some w) :
    (∀ j, preflight q.source (batchOf q j) = some (queue j (grants p w))) ∧
    (grants p w).map Prod.fst = (route p).map Ticket.job ∧ (grants p w).length = 32 := by
  obtain ⟨ok,a,b⟩ := (admission q w).mp h
  obtain ⟨l,r,_⟩ := (rechecked _ _).mp ok
  obtain ⟨x,y,_⟩ := schedule p
  obtain ⟨u,v,e⟩ := fifo (route p) w.left w.right (y.trans a.symm) (x.trans b.symm)
  refine ⟨?_,e,?_⟩
  · intro j
    cases j
    · rw [grants,u]; exact l
    · rw [grants,v]; exact r
  · have len := congrArg List.length e
    simp only [List.length_map] at len
    exact len.trans (path_length _ _ _)

theorem simulation (p : Policy) (m : Modes) (w : Prepared) :
    let r := service p m w
    r.log = serve m (fun _ => none) (grants p w) ∧
    r.tickets = (route p).take r.log.trace.length ∧
    r.log.trace = (reached (grants p w)).map (fun (j,x) => (j,expected x)) ∧
    r.log.failed = failure (grants p w) := by
  obtain ⟨l,r⟩ := simulate p m 32 {} (fun _ => none) w.left w.right
  refine ⟨l,?_,?_⟩
  · simpa only [service,Log.trace,List.length_map,route] using r
  · dsimp only [service]
    rw [l]
    exact trace_exact _ _ _ (fun _ => initial)

private theorem cut (gs : List Grant) :
    reached gs <+: gs ∧ (failure gs = none → reached gs = gs) := by
  induction gs with
  | nil => simp [reached]
  | cons g gs ih =>
    obtain ⟨j,x⟩ := g
    by_cases bad : expected x = .refuse
    · simp [failure,reached,bad]
    · simp [failure,reached,bad,ih.1]
      exact ih.2

private theorem audit_take (ts : List Ticket) (n a b x y : Nat)
    (h : audit a b x y ts = true) : audit a b x y (ts.take n) = true := by
  induction ts generalizing n a b x y with
  | nil => simp [audit]
  | cons t ts ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.take_succ_cons,audit]
      rw [audit] at h
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).1,
        ih _ _ _ _ _ (Bool.and_eq_true_iff.mp h).2⟩

/-- Every charged ticket corresponds to the same job in the log. The
final refusal is excluded from the FIFO and wait observation. -/
theorem guarded (p : Policy) (m : Modes) {q : Request} {w : Prepared} (h : prepare q = some w) :
    let r := service p m w
    r.tickets.map Ticket.job = r.log.trace.map Prod.fst ∧ r.tickets.length ≤ 32 ∧
    audit 0 0 0 0 r.committed = true ∧
    (r.complete = true ↔ failure (grants p w) = none) := by
  obtain ⟨_,order,len⟩ := binding p h
  obtain ⟨_,tickets,tr,stop⟩ := simulation p m w
  obtain ⟨pref,full⟩ := cut (grants p w)
  have size : (route p).length = 32 := by
    simpa [len] using (congrArg List.length order).symm
  dsimp only
  rw [Receipt.complete,Receipt.committed,tickets,tr,stop,List.length_map]
  refine ⟨?_,by simp [size]; omega,?_,?_⟩
  · rw [List.map_take,← order,List.map_map,← List.map_take,← List.prefix_iff_eq_take.mp pref]
    rfl
  · split
    · rw [List.dropLast_eq_take,List.take_take]
      exact audit_take _ _ _ _ _ _ (schedule p).2.2
    · exact audit_take _ _ _ _ _ _ (schedule p).2.2
  · cases f : failure (grants p w) with
    | none => simp [full f,len,size]
    | some j => simp

theorem denial (p : Policy) (old : Scores) (q : Request) :
    replayStaged p old q = (old,none) ↔ prepare q = none := by
  cases h : prepare q <;> simp [replayStaged,h]

theorem publication (p : Policy) (old : Scores) {q : Request} {w : Prepared}
    (h : prepare q = some w) :
    replayStaged p old q =
      (if failure (grants p w) = none then w.candidate else old,
        some (service p (learned old) w)) := by
  simp only [replayStaged,h,(guarded p (learned old) h).2.2.2]

def finishedScore (request : Policy × Request) : Option Scores := do
  let w ← prepare request.2
  if failure (grants request.1 w) = none then some w.candidate else none

/-- Even changing the grant rule between requests cannot retain a score
from a denied or interrupted service. Only the last signed success counts. -/
theorem last_completed (old : Scores) (qs : List (Policy × Request)) :
    qs.foldl (fun s x => (replayStaged x.1 s x.2).1) old =
      (qs.filterMap finishedScore).getLast?.getD old := by
  induction qs generalizing old with
  | nil => rfl
  | cons x xs ih =>
    have one : (replayStaged x.1 old x.2).1 = (finishedScore x).getD old := by
      cases h : prepare x.2 with
      | none => simp [replayStaged,h,finishedScore]
      | some w =>
        rw [publication x.1 old h]
        cases e : failure (grants x.1 w) <;> simp [finishedScore,h,e]
    rw [List.foldl_cons,ih,one,List.filterMap_cons]
    cases finishedScore x <;> simp [List.getLast?_cons]

/-- Failure retains both slots and all score bits, regardless of the
next release or an unprocessed peer suffix. -/
theorem terminal (p : Policy) (old : Scores) {q : Request} {w : Prepared}
    (h : prepare q = some w) (xs ys : List Grant) (j : Bool) (x : Trial)
    (e : grants p w = xs ++ (j,x) :: ys)
    (bad : ¬pass x) (again : observed x.entry.window x.second ≠ recount x.entry.window)
    (live : (serve (learned old) (fun _ => none) xs).failed = none) :
    let before := serve (learned old) (fun _ => none) xs
    let r := service p (learned old) w
    replayStaged p old q = (old,some r) ∧
    r.log = ⟨before.slots,some j,before.events ++
      [(j,attempt (learned old j) (before.slots j) x)]⟩ ∧
    r.committed = (route p).take before.events.length := by
  obtain ⟨l,t,_,f⟩ := simulation p (learned old) w
  rw [e,terminal_pair _ _ (fun _ => initial) _ _ bad again xs ys live] at l
  dsimp only
  refine ⟨?_,l,?_⟩
  · rw [publication p old h,← f,l]; rfl
  · rw [Receipt.committed,t,l,Log.trace,List.length_map,List.length_append,
      List.length_singleton]
    have len : (route p).length = 32 := path_length _ _ _
    have bound := (guarded p (learned old) h).2.1
    have ev := congrArg List.length (guarded p (learned old) h).1
    simp only [List.length_map,l,Log.trace,List.length_append,List.length_singleton] at ev
    simp only [Option.isSome_some,ite_true,List.dropLast_eq_take,List.length_take,List.take_take]
    congr 1
    omega

theorem job_prefix (p : Policy) (m : Modes) {q : Request} {w : Prepared}
    (h : prepare q = some w) (j : Bool) :
    let r := service p m w
    let a := r.log.job j
    let b := batchOf q j
    Safe a.slot ∧ a.published <+: b.frames.map (typedCount (comparison 7)) ∧
    (r.complete = true → a.published.length = b.frames.length) ∧
    a.rows.length ≤ 16 ∧ (calls a).length ≤ 256 ∧ checks (calls a) ≤ 16 ∧
    Recompile.RV64.Adaptive.Schedule.words (calls a) ≤ 512 ∧
    Recompile.RV64.Adaptive.Schedule.words (calls a) ≤ b.bodyBudget.toNat := by
  have ok := (binding p h).1 j
  obtain ⟨_,_,_,cap,budget,eq,_⟩ := (admission_iff _ _ _).mp ok
  let gs := grants p w
  have pref : queue j (reached gs) <+: queue j gs := List.IsPrefix.filterMap _ (cut gs).1
  have len := pref.length_le
  obtain ⟨rows,n,words,c⟩ := run_bounds (m j) none initial
    ((queue j (reached gs)).map Command.submit)
  rw [List.length_map] at rows
  unfold gs at rows n words c len
  dsimp only
  rw [(simulation p m w).1,projection _ _ _ (fun _ => initial)]
  refine ⟨(run_exact _ _ initial _).2.1,?_,?_,by omega,by omega,by omega,by omega,by omega⟩
  · have signed (xs : List Trial) :
        counts (xs.map Command.submit) <+: (xs.map submitted).map (typedCount (comparison 7)) := by
      induction xs with
      | nil => exact List.prefix_refl _
      | cons x xs ih =>
        simp only [List.map_cons,counts]
        split
        · exact List.cons_prefix_cons.mpr ⟨rfl,ih⟩
        · simp
    rw [eq,committed_prefix _ _ initial]
    exact (signed _).trans ((pref.map submitted).map _)
  · intro done
    have f := (guarded p m h).2.2.2.mp done
    have all := (cut _).2 f
    rw [all]
    apply (job_exact ok (m j)).2.2.2.2.1
    have proj := projection m (grants p w) (fun _ => none) (fun _ => initial) j
    rw [all] at proj
    rw [auditRun,← proj,← (simulation p m w).1]
    simp [Log.job,(simulation p m w).2.2.2,f]

/-- A change of slot strategy cannot buy cheaper scheduling by stopping
early. All dispatches including a terminal one are common costs. -/
theorem break_even (p : Policy) (t : Tariff) (extra : Nat) (old : Scores)
    {q : Request} {w : Prepared} (h : prepare q = some w) (fixed : Modes) :
    let m := learned old
    let r := service p m w
    let f := service p fixed w
    (replayStaged p old q).2 = some r ∧ r.log.trace = f.log.trace ∧
    r.tickets = f.tickets ∧ r.committed = f.committed ∧
    (extra + overhead t r.log + price t p q m r < price t p q fixed f ↔
     extra + overhead t r.log + scansBoth t m r.log < scansBoth t fixed f.log) := by
  obtain ⟨l,a,b,c⟩ := simulation p (learned old) w
  obtain ⟨k,x,y,z⟩ := simulation p fixed w
  dsimp only
  have same := b.trans y.symm
  rw [same] at a
  have tickets := a.trans x.symm
  have committed : (service p (learned old) w).committed = (service p fixed w).committed := by
    rw [Receipt.committed,Receipt.committed,tickets,c,z]
  refine ⟨by rw [publication p old h],same,tickets,committed,?_⟩
  simp only [price,tickets,committed,units,same]
  have rates (m : Recompile.RV64.Adaptive.Rolling.Mode) (r : Run) :
      scans { t.base.rates with dispatch := 2 } m r = scans t.base.rates m r := by
    unfold scans
    apply congrArg (fun f => (r.rows.map f).sum)
    funext row
    cases row <;> rfl
  simp only [scansBoth,total,l,k,rates,
    projection _ _ _ (fun _ => initial),(run_exact _ _ initial _).1]
  omega

end AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged
