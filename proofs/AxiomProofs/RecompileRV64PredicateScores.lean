import AxiomLang.RecompileRV64PredicateScores
import AxiomProofs.RecompileRV64PredicateCountReplay

open Recompile.Wasm (Bytes)
open Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Predicate.CountReplay.Learning
open Recompile.RV64.Adaptive.Rolling (Mode)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open AxiomProofs.Recompile.RV64.Adaptive.Rolling
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning

/-- Independent endpoint specification for the sum of stride excesses. -/
def endpoint (prev : Nat) (fs : List Frame) :=
  fs.foldl (fun _ f => f.window.cursor.toNat) prev

private theorem telescope (stream : UInt8) (prev n : Nat) (fs : List Frame)
    (h : gaps stream prev fs = some n) :
    endpoint prev fs = prev + fs.length + n := by
  induction fs generalizing n prev with
  | nil =>
    simp [gaps] at h
    simp [endpoint,← h]
  | cons f fs ih =>
    simp only [gaps,guard] at h
    split at h
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k,hk,e⟩ := Option.bind_eq_some_iff.mp rest
      have tail := ih _ _ hk
      cases Option.some.inj e
      simp only [endpoint,List.foldl_cons,List.length_cons] at tail ⊢
      omega
    · contradiction

theorem score_exact {fs : List Frame} {s : Fin 16} (h : score fs = some s) :
    endpoint 0 fs = fs.length - 1 + s.val ∧ s.val ≤ fs.length - 1 ∧ s.val ≤ 15 := by
  cases fs with
  | nil => simp [score] at h
  | cons f fs =>
    simp only [score,guard] at h
    split at h
    · rename_i zero
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k,hk,e⟩ := Option.bind_eq_some_iff.mp rest
      split at e
      · rename_i cap
        cases Option.some.inj e
        simpa [endpoint,zero] using And.intro (telescope _ _ _ _ hk)
          (And.intro cap.1 (Nat.le_of_lt_succ cap.2))
      · contradiction
    · contradiction

theorem rechecked (q : Request) (p : Prepared) :
    preparePair q = some p ↔
    preflight q.source q.left = some p.left ∧ preflight q.source q.right = some p.right ∧
    score q.left.frames = some p.candidate.left ∧ score q.right.frames = some p.candidate.right := by
  rcases p with ⟨xs,ys,⟨a,b⟩⟩
  simp [preparePair,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,hx,_,hy,_,ha,_,hb,rfl,rfl,rfl,rfl⟩
    exact ⟨hx,hy,ha,hb⟩
  · rintro ⟨hx,hy,ha,hb⟩
    exact ⟨_,hx,_,hy,_,ha,_,hb,rfl,rfl,rfl,rfl⟩

theorem denial (old : Scores) (q : Request) :
    step old q = (old,none) ↔ preparePair q = none := by
  cases h : preparePair q <;> simp [step,h]

def auditRun (m : Mode) (xs : List Trial) := run m none (xs.map Command.submit)

/-- This applies independently to either dispatched job, even with an
arbitrary learned preference. No prior cache or funding is inherited. -/
theorem job_exact {b : Bytes} {batch : Batch} {xs : List Trial}
    (a : preflight b batch = some xs) (m : Mode) :
    let r := auditRun m xs
    b = encode 7 ∧ (∀ x ∈ xs, Bound x) ∧ Safe r.slot ∧
    r.published = (batch.frames.take r.published.length).map (typedCount (comparison 7)) ∧
    (r.stopped = false → r.published.length = batch.frames.length) ∧
    (calls r).length ≤ 256 ∧ Recompile.RV64.Adaptive.Schedule.words (calls r) ≤ 512 ∧
    Recompile.RV64.Adaptive.Schedule.words (calls r) ≤ batch.bodyBudget.toNat ∧
    checks (calls r) ≤ 16 := by
  have exec : CountReplay.replay m none b batch = .executed (auditRun m xs) := by
    simp only [CountReplay.replay,a,auditRun]
  obtain ⟨_,src,_,_,_,_,all⟩ := (admission_iff _ _ _).mp a
  obtain ⟨_,_,checked,_,_,_,_,_,out,safe,_⟩ := published_exact initial exec
  obtain ⟨_,rfl⟩ := checkIntent_iff.mp checked
  exact ⟨src,all,safe,out,complete initial exec,(resource_bound initial exec).2.2⟩

/-- Both the returned state and audit are determined by the two rechecked
jobs. Even a complete first job cannot publish one half of a pair. -/
theorem publication (old : Scores) {q : Request} {p : Prepared} (h : preparePair q = some p) :
    let x := auditRun (choose old.left) p.left
    let y := auditRun (choose old.right) p.right
    step old q =
      if x.stopped then (old,some ⟨x,none,none⟩)
      else if y.stopped then (old,some ⟨x,some y,none⟩)
      else (p.candidate,some ⟨x,some y,some p.candidate⟩) := by
  simp only [step,h,execute,auditRun]
  by_cases hx : (run (choose old.left) none (p.left.map Command.submit)).stopped = true
  · simp [hx]
  · by_cases hy : (run (choose old.right) none (p.right.map Command.submit)).stopped = true <;>
      simp [hx,hy]

/-- A terminal attempt preserves the preceding slot including the selector.
Its single extra row is private. This also covers failure in job B. -/
theorem terminal_slot (m : Mode) (xs ys : List Trial) (x : Trial)
    (bad : ¬pass x) (again : observed x.entry.window x.second ≠ recount x.entry.window)
    (live : (auditRun m xs).stopped = false) :
    let before := auditRun m xs
    let after := auditRun m (xs ++ x :: ys)
    after.stopped = true ∧ after.slot = before.slot ∧ after.published = before.published ∧
    after.rows = before.rows ++ [some (attempt m before.slot x)] := by
  have inv := (run_exact m none initial (xs.map Command.submit)).2.1
  have no := (attempt_exact m _ inv x).2.2.2.1
  rw [ite_eq_right bad,ite_eq_right again] at no
  simp [auditRun,List.map_append,rollback m none initial _ _ x bad again live,Run.published,no]

/-- Independent of learned preferences and execution. A refusal in
either signed oracle history discards the entire candidate pair. -/
def completion (q : Request) : Option Scores := do
  let p ← preparePair q
  if Mark.refuse ∈ history (p.left.map Command.submit) ∨
      Mark.refuse ∈ history (p.right.map Command.submit) then none
  else some p.candidate

private theorem retained (old : Scores) (q : Request) :
    (step old q).1 = (completion q).getD old := by
  cases h : preparePair q with
  | none => simp [step,completion,h]
  | some p =>
    rw [publication old h]
    simp only [completion,h,auditRun,(run_exact _ none initial _).2.2]
    by_cases hx : Mark.refuse ∈ history (p.left.map Command.submit)
    · simp [hx]
    · by_cases hy : Mark.refuse ∈ history (p.right.map Command.submit) <;> simp [hx,hy]

/-- Any finite history, with only one bounded pair carried by the caller. -/
theorem last_completed (old : Scores) (qs : List Request) :
    qs.foldl (fun s q => (step s q).1) old =
      (qs.filterMap completion).getLast?.getD old := by
  induction qs generalizing old with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons,ih,retained,List.filterMap_cons]
    cases completion q <;> simp [List.getLast?_cons]

private theorem stop_eq (a b : Mode) (xs : List Command) :
    (run a none xs).stopped = (run b none xs).stopped := by
  simp only [Bool.eq_iff_iff,(run_exact _ none initial xs).2.2]

def observe (r : Audit) :=
  (r.left.rows.map mark, r.right.map fun y => y.rows.map mark)

/-- Including all numeric publications, retry flags and terminal refusal.
The baseline receives the same checked work, with no learned state. -/
theorem same_effects (p : Prepared) (a b u v : Mode) :
    observe (execute a b p) = observe (execute u v p) := by
  simp only [observe,execute,stop_eq a u,stop_eq b v]
  split <;> simp only [Option.map_some,(run_exact _ none initial _).1]

/-- Identical refusal boundaries imply identical common costs, including
a checked but undispatched second job. Charge selection and training even
on failure. Extra acquisition costs must fit in the remaining margin. -/
theorem break_even (t : Tariff) (extra : Nat) (old : Scores) {q : Request}
    {p : Prepared} (h : preparePair q = some p) (u v : Mode) :
    let a := choose old.left
    let b := choose old.right
    let r := execute a b p
    let fixed := execute u v p
    (step old q).2 = some r ∧
    (extra + training t r + cost t q a b r < cost t q u v fixed ↔
      extra + training t r + work t a b r < work t u v fixed) := by
  constructor
  · simp only [step,h]
  · simp only [cost,work,execute,stop_eq (choose old.left) u,
      stop_eq (choose old.right) v]
    split
    · simp only [Option.map_none,Option.getD_none,total,(run_exact _ none initial _).1]
      omega
    · simp only [Option.map_some,Option.getD_some,total,(run_exact _ none initial _).1]
      omega

end AxiomProofs.Recompile.RV64.Predicate.CountReplay.Learning
