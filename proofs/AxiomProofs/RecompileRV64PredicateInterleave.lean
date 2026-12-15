import AxiomLang.RecompileRV64PredicateInterleave
import AxiomProofs.RecompileRV64PredicateScores

open Recompile.Wasm (Bytes)
open Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Predicate.CountReplay.Learning
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave
open Recompile.RV64.Adaptive.Rolling (Mode Cache)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open AxiomProofs.Recompile.RV64.Adaptive.Rolling
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning.Interleave

/-- Independent signed oracle. Include the failed grant in work only. -/
def reached : List Grant → List Grant
  | [] => []
  | (j,x) :: xs => (j,x) :: if expected x = .refuse then [] else reached xs

def failure : List Grant → Option Bool
  | [] => none
  | (j,x) :: xs => if expected x = .refuse then some j else failure xs

def queue (j : Bool) (gs : List Grant) :=
  gs.filterMap fun (k,x) => if k = j then some x else none

private theorem next_safe {m : Modes} {s : Slots} {j : Bool} {x : Trial} {c : Cache}
    (h : ∀ k, Safe (s k)) (a : (attempt (m j) (s j) x).install = some c) :
    ∀ k, Safe (replace s j c k) := by
  intro k
  by_cases eq : j = k
  · subst k
    obtain ⟨t,ht⟩ := (attempt_exact _ _ (h j) x).2.2.2.2 c a
    simp only [replace,ite_true]
    intro u hu
    cases Option.some.inj hu
    exact ⟨_,t,ht⟩
  · simpa [replace,eq] using h k

/-- Exact global order, including recovery flags and the first terminal
refusal. All block modes refine the same chronological trace. -/
theorem trace_exact (m : Modes) (gs : List Grant) (s : Slots) (h : ∀ j, Safe (s j)) :
    (serve m s gs).trace = (reached gs).map (fun (j,x) => (j,expected x)) ∧
    (serve m s gs).failed = failure gs := by
  induction gs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨j,x⟩ := g
    have e := (attempt_exact (m j) _ (h j) x).1
    cases a : (attempt (m j) (s j) x).install with
    | none =>
      have bad : expected x = .refuse := by rw [← e,mark,a]
      simp [serve,a,Log.trace,reached,failure,e,bad]
    | some c =>
      have good : expected x ≠ .refuse := by rw [← e,mark,a]; simp
      have tail := ih _ (next_safe h a)
      simp only [Log.trace] at tail
      simp [serve,a,Log.trace,reached,failure,e,good,tail]

/-- A failed retry adds just one charged event after a completed prefix.
Both final slots, including the peer selector, are unchanged for any suffix. -/
theorem terminal_pair (m : Modes) (s : Slots) (h : ∀ j, Safe (s j)) (j : Bool) (x : Trial)
    (bad : ¬pass x) (again : observed x.entry.window x.second ≠ recount x.entry.window)
    (xs ys : List Grant) (live : (serve m s xs).failed = none) :
    let before := serve m s xs
    serve m s (xs ++ (j,x) :: ys) =
      ⟨before.slots,some j,before.events ++ [(j,attempt (m j) (before.slots j) x)]⟩ := by
  induction xs generalizing s with
  | nil =>
    have no := (attempt_exact (m j) _ (h j) x).2.2.2.1
    rw [ite_eq_right bad,ite_eq_right again] at no
    simp [serve,no]
  | cons g xs ih =>
    obtain ⟨k,y⟩ := g
    cases a : (attempt (m k) (s k) y).install with
    | none => simp [serve,a] at live
    | some c =>
      simp only [serve,a] at live
      simp only [List.cons_append,serve,a,ih _ (next_safe h a) live]

/-- Exact projection includes the last good slot and the private reports.
The peer's failure cannot advance this queue or clear its selector. -/
theorem projection (m : Modes) (gs : List Grant) (s : Slots) (h : ∀ j, Safe (s j)) (k : Bool) :
    (serve m s gs).job k =
      run (m k) (s k) ((queue k (reached gs)).map Command.submit) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨j,x⟩ := g
    have e := (attempt_exact (m j) _ (h j) x).1
    cases a : (attempt (m j) (s j) x).install with
    | none =>
      have bad : expected x = .refuse := by rw [← e,mark,a]
      by_cases eq : j = k
      · subst k
        simp [serve,a,Log.job,reached,bad,queue,run]
      · simp [serve,a,Log.job,reached,bad,queue,run,eq]
    | some c =>
      have good : expected x ≠ .refuse := by rw [← e,mark,a]; simp
      have tail := ih _ (next_safe h a)
      by_cases eq : j = k
      · subst k
        have same : replace s j c j = some c := by simp [replace]
        rw [same] at tail
        simp only [serve,a,reached,ite_eq_right good,queue,List.filterMap_cons,ite_true,
          List.map_cons,run,Run.prepend,Log.job]
        exact congrArg (fun r => r.prepend (some (attempt (m j) (s j) x))) tail
      · have same : replace s j c k = s k := by simp [replace,eq]
        rw [same] at tail
        simpa [serve,a,reached,good,queue,eq,Log.job] using tail

private theorem fifo (j : Bool) (xs ys : List Trial) :
    queue j (weave xs ys) = if j then ys else xs := by
  induction xs generalizing ys with
  | nil => cases j <;> simp [queue,weave,List.filterMap_map,Function.comp_def]
  | cons x xs ih =>
    cases ys with
    | nil => cases j <;> simp [queue,weave,List.filterMap_map,Function.comp_def]
    | cons y ys =>
      cases j <;> simp [queue,weave] at ih ⊢ <;> exact ih ys

open _root_.Recompile.RV64.Adaptive.Schedule.Resume.Fair (System Dispatch pick plan)

/-- Project remaining depths and the dispatch register into FAIR. Caches
are immaterial to readiness. A fresh one-window grant always hands off. -/
def follows : Dispatch → List Grant → Prop
  | _, [] => True
  | d, (j,x) :: gs =>
    let ready : System :=
      { a := { released := (queue false ((j,x) :: gs)).length }
        b := { released := (queue true ((j,x) :: gs)).length }
        active := d }
    j = pick ready ∧ follows (plan .one d j (ready.line (!j)).depth).next gs

private theorem solo (j preferred : Bool) (xs : List Trial) :
    follows ⟨preferred,0,0⟩ (xs.map (Prod.mk j)) := by
  induction xs generalizing preferred with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [List.map_cons,follows]
    constructor
    · cases preferred <;> cases j <;>
        simp [pick,System.line,Recompile.RV64.Adaptive.Schedule.Resume.Fair.Line.depth,
          queue,List.filterMap_map,Function.comp_def]
    · exact ih (!j)

theorem fair_plan (xs ys : List Trial) : follows {} (weave xs ys) := by
  induction xs generalizing ys with
  | nil => exact solo true false ys
  | cons x xs ih =>
    cases ys with
    | nil => exact solo false false (x :: xs)
    | cons y ys =>
      rw [weave,follows]
      refine ⟨rfl,?_⟩
      change follows ⟨true,0,0⟩ ((true,y) :: weave xs ys)
      rw [follows]
      exact ⟨rfl,ih ys⟩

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

/-- A continuously ready job is in the next two grants. -/
def Prompt (tags : List Bool) : Prop :=
  ∀ n j, j ∈ tags.drop n → j ∈ (tags.drop n).take 2

private theorem drain (j : Bool) (xs : List Trial) :
    Prompt ((xs.map (Prod.mk j)).map Prod.fst) := by
  intro n k
  rw [List.map_map]
  change k ∈ (xs.map (fun _ => j)).drop n → k ∈ ((xs.map (fun _ => j)).drop n).take 2
  simp only [List.map_const',List.drop_replicate,List.take_replicate,List.mem_replicate]
  rintro ⟨h,rfl⟩
  exact ⟨by omega,rfl⟩

private theorem prompt (xs ys : List Trial) : Prompt ((weave xs ys).map Prod.fst) := by
  induction xs generalizing ys with
  | nil => exact drain true ys
  | cons x xs ih =>
    cases ys with
    | nil => exact drain false (x :: xs)
    | cons y ys =>
      intro n j
      simp only [weave,List.map_cons]
      match n with
      | 0 => cases j <;> simp
      | 1 =>
        cases j with
        | true => simp
        | false =>
          cases xs with
          | nil => simp [weave]
          | cons a as' => cases ys <;> simp [weave]
      | n+2 => exact ih ys n j

/-- Actual grants form a prefix of a prompt plan. At any offset with two
grants left in the trace, every still-ready job receives one of those two.
A terminal event may instead stop service before the second grant. -/
theorem wait_bound (p : Prepared) (m : Modes) :
    let plan := (weave p.left p.right).map Prod.fst
    let actual := (dispatch m p).trace.map Prod.fst
    actual <+: plan ∧ ∀ n j, j ∈ plan.drop n → 2 ≤ (actual.drop n).length →
      j ∈ (actual.drop n).take 2 := by
  have pref : (dispatch m p).trace.map Prod.fst <+: (weave p.left p.right).map Prod.fst := by
    rw [dispatch,(trace_exact m _ _ (fun _ => initial)).1,List.map_map]
    exact List.IsPrefix.map Prod.fst (cut _).1
  refine ⟨pref,?_⟩
  intro n j ready two
  have mem := prompt _ _ n j ready
  obtain ⟨tail,e⟩ := pref
  rw [← e,List.drop_append_of_le_length (by simp only [List.length_drop] at two; omega),
    List.take_append_of_le_length two] at mem
  exact mem

def batchOf (q : Request) (j : Bool) := if j then q.right else q.left

private theorem checked {q : Request} {p : Prepared} (h : preparePair q = some p) (j : Bool) :
    preflight q.source (batchOf q j) = some (queue j (weave p.left p.right)) := by
  obtain ⟨a,b,_⟩ := (rechecked _ _).mp h
  rw [fifo]
  cases j
  · exact a
  · exact b

private theorem signed (xs : List Trial) :
    counts (xs.map Command.submit) <+: (xs.map submitted).map (typedCount (comparison 7)) := by
  induction xs with
  | nil => exact List.prefix_refl _
  | cons x xs ih =>
    simp only [List.map_cons,counts]
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl,ih⟩
    · simp

theorem job_prefix {q : Request} {p : Prepared} (h : preparePair q = some p)
    (m : Modes) (j : Bool) :
    let r := dispatch m p
    let b := batchOf q j
    let a := r.job j
    Safe a.slot ∧ a.published <+: b.frames.map (typedCount (comparison 7)) ∧
    (r.failed = none → a.published.length = b.frames.length) ∧
    a.rows.length ≤ 16 ∧
    Recompile.RV64.Adaptive.Schedule.words (calls a) ≤ b.bodyBudget.toNat := by
  have ok := checked h j
  obtain ⟨_,_,_,cap,budget,eq,_⟩ := (admission_iff _ _ _).mp ok
  let gs := weave p.left p.right
  have pref : queue j (reached gs) <+: queue j gs := List.IsPrefix.filterMap _ (cut gs).1
  have len := pref.length_le
  obtain ⟨rows,_,words,_⟩ := run_bounds (m j) none initial
    ((queue j (reached gs)).map Command.submit)
  rw [List.length_map] at rows
  unfold gs at rows words len
  simp only [dispatch,projection _ _ _ (fun _ => initial)]
  refine ⟨(run_exact _ _ initial _).2.1,?_,?_,by omega,by omega⟩
  · rw [eq,committed_prefix _ _ initial]
    exact (signed _).trans ((pref.map submitted).map _)
  · intro done
    rw [(trace_exact _ _ _ (fun _ => initial)).2] at done
    rw [(cut _).2 done]
    have proj := projection m (weave p.left p.right) (fun _ => none) (fun _ => initial) j
    rw [(cut _).2 done] at proj
    apply (job_exact ok (m j)).2.2.2.2.1
    rw [auditRun,← proj]
    simp [Log.job,(trace_exact _ _ _ (fun _ => initial)).2,done]

private theorem per_job (p : Prepared) (m : Modes) (j : Bool) :
    let a := (dispatch m p).job j
    (calls a).length ≤ 16 * a.rows.length ∧
    Recompile.RV64.Adaptive.Schedule.words (calls a) ≤ 32 * a.rows.length ∧
    checks (calls a) ≤ a.rows.length := by
  simp only [dispatch,projection _ _ _ (fun _ => initial)]
  exact (run_bounds _ _ initial _).2

theorem aggregate {q : Request} {p : Prepared} (h : preparePair q = some p) (m : Modes) :
    let r := dispatch m p
    let a := calls (r.job false)
    let b := calls (r.job true)
    r.events.length ≤ 32 ∧ a.length + b.length ≤ 512 ∧
    Recompile.RV64.Adaptive.Schedule.words a + Recompile.RV64.Adaptive.Schedule.words b ≤ 1024 ∧
    checks a + checks b ≤ 32 := by
  have rows (es : List (Bool × Attempt)) :
      es.length = (es.filterMap fun (j,a) => if j = false then some (some a) else none).length +
        (es.filterMap fun (j,a) => if j = true then some (some a) else none).length := by
    induction es with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨_|_,a⟩ <;> simp at ih ⊢ <;> omega
  have bound (j : Bool) := (job_prefix h m j).2.2.2.1
  have eq : (dispatch m p).events.length = ((dispatch m p).job false).rows.length +
      ((dispatch m p).job true).rows.length := rows _
  have a := per_job p m false
  have b := per_job p m true
  have x := bound false
  have y := bound true
  dsimp only at a b ⊢
  omega

/-- Any first refusal still appears in the full independent history of
its own job. Conversely, finishing the plan finishes both projections. -/
private theorem finished (p : Prepared) (m : Modes) :
    (dispatch m p).failed = none ↔
      (auditRun (m false) p.left).stopped = false ∧
      (auditRun (m true) p.right).stopped = false := by
  let gs := weave p.left p.right
  have proj (j : Bool) : (dispatch m p).job j = auditRun (m j) (queue j (reached gs)) :=
    projection m gs _ (fun _ => initial) j
  constructor
  · intro ok
    have full := (cut gs).2 (((trace_exact m gs _ (fun _ => initial)).2).symm.trans ok)
    have done (j : Bool) : (auditRun (m j) (queue j gs)).stopped = false := by
      rw [← full,← proj]
      simp [Log.job,ok]
    exact ⟨by simpa [gs,fifo] using done false,by simpa [gs,fifo] using done true⟩
  · intro ok
    cases bad : (dispatch m p).failed with
    | none => rfl
    | some j =>
      have stopped : (auditRun (m j) (queue j (reached gs))).stopped = true := by
        rw [← proj]
        simp [Log.job,bad]
      have pref : queue j (reached gs) <+: queue j gs := List.IsPrefix.filterMap _ (cut gs).1
      obtain ⟨tail,e⟩ := pref
      have whole : (auditRun (m j) (queue j gs)).stopped = true := by
        rw [← e,auditRun,List.map_append,terminal _ _ _ _ stopped]
        exact stopped
      cases j <;> simp [gs,fifo,ok] at whole

theorem denial (old : Scores) (q : Request) :
    replayPair old q = (old,none) ↔ preparePair q = none := by
  cases h : preparePair q <;> simp [replayPair,h]

theorem publication (old : Scores) {q : Request} {p : Prepared} (h : preparePair q = some p) :
    replayPair old q =
      (if failure (weave p.left p.right) = none then p.candidate else old,
        some (dispatch (learned old) p)) := by
  have e := (trace_exact (learned old) (weave p.left p.right) (fun _ => none) (fun _ => initial)).2
  simp only [replayPair,h,dispatch,e]
  cases failure (weave p.left p.right) <;> rfl

/-- Scores agree across scheduling policies, even though the logs can differ. -/
theorem last_completed (old : Scores) (qs : List Request) :
    qs.foldl (fun s q => (replayPair s q).1) old =
      (qs.filterMap completion).getLast?.getD old := by
  have same : (fun s q => (replayPair s q).1) = (fun s q => (step s q).1) := by
    funext s q
    cases h : preparePair q with
    | none => simp [replayPair,step,h]
    | some p =>
      rw [Learning.publication s h]
      have ok := finished p (learned s)
      change (dispatch (learned s) p).failed = none ↔
        (auditRun (choose s.left) p.left).stopped = false ∧
        (auditRun (choose s.right) p.right).stopped = false at ok
      cases f : (dispatch (learned s) p).failed <;>
        cases a : (auditRun (choose s.left) p.left).stopped <;>
        cases b : (auditRun (choose s.right) p.right).stopped <;>
        simp [replayPair,h,f,a,b] at ok ⊢
  rw [same,Learning.last_completed]

def scansBoth (t : Tariff) (m : Modes) (r : Log) :=
  scans t.base.rates (m false) (r.job false) + scans t.base.rates (m true) (r.job true)

/-- Compare on the same chronology. The first refusal and all job changes
are mode independent, so the whole margin must come from the scans. -/
theorem break_even (t : Tariff) (switch extra : Nat) (old : Scores) {q : Request}
    {p : Prepared} (h : preparePair q = some p) (fixed : Modes) :
    let m := learned old
    let r := dispatch m p
    let f := dispatch fixed p
    (replayPair old q).2 = some r ∧ r.trace = f.trace ∧
    (extra + overhead t r + units t switch q m r < units t switch q fixed f ↔
     extra + overhead t r + scansBoth t m r < scansBoth t fixed f) := by
  refine ⟨by simp only [replayPair,h],?_,?_⟩
  · simp only [dispatch,(trace_exact _ _ _ (fun _ => initial)).1]
  · simp only [units,scansBoth,total,dispatch,(trace_exact _ _ _ (fun _ => initial)).1,
      projection _ _ _ (fun _ => initial),(run_exact _ _ initial _).1]
    omega

end AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning.Interleave
