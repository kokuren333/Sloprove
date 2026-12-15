import AxiomLang.RecompileRV64CountRecovery
import AxiomProofs.RecompileRV64Mixed

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride (mixedDraft mixed)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open Recompile.RV64.Adaptive.Schedule.Resume.Fair (Entry)

namespace AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

private def force (e : Entry) (v : Bool) : Entry :=
  ⟨{ e.window with last := { e.window.last with veto := v } },e.authorized,e.bounded⟩

-- The existing mixed executor checks the veto after the private calls.
private theorem sameDraft (m : Mode) (s : Option Cache) (e : Entry) (v : Bool) :
    mixedDraft m s (force e v).window = mixedDraft m s e.window := by
  cases s <;> rfl

theorem draft_exact (m : Mode) (s : Option Cache) (h : Safe s) (e : Entry) :
    ∃ t, (mixedDraft m s e.window).candidate = some (snapshot e.window t) := by
  obtain ⟨pub,t,eq⟩ := mixed_installed m s h (force e false)
  rw [mixed,sameDraft] at pub eq
  have v : (force e false).window.last.veto = false := rfl
  have snap : snapshot (force e false).window t = snapshot e.window t := rfl
  cases c : (mixedDraft m s e.window).candidate <;>
    simp [commit,v,c,snap] at pub eq
  exact ⟨t,congrArg some eq⟩

def observed (w : Window) (fault : Option UInt8) :=
  (fault.map UInt8.toNat).getD (recount w)

def pass (x : Trial) := observed x.entry.window x.first = recount x.entry.window ∧
  x.entry.window.last.veto = false

instance (x : Trial) : Decidable (pass x) := by unfold pass; infer_instance

def expected (x : Trial) :=
  let w := x.entry.window
  if pass x then Mark.publish (recount w) false
  else if observed w x.second = recount w then Mark.publish (recount w) true
  else Mark.refuse

private theorem observed_eq (w : Window) (t : State) (fault : Option UInt8) :
    (disturb (some (snapshot w t)) fault).map Cache.count = some (observed w fault) := rfl

private theorem restore (w : Window) (t : State) (fault : Option UInt8)
    (ok : observed w fault = recount w) :
    disturb (some (snapshot w t)) fault = some (snapshot w t) := by
  change some { snapshot w t with count := observed w fault } = _
  rw [ok]
  rfl

/-- Bind the actual installed selector and bits to the successful pass.
The two readings also distinguish a skipped retry from a failed retry. -/
theorem attempt_exact (m : Mode) (s : Option Cache) (h : Safe s) (x : Trial) :
    let a := attempt m s x
    let w := x.entry.window
    mark (some a) = expected x ∧
    a.first = some (observed w x.first) ∧
    a.second = (if pass x then none else some (observed w x.second)) ∧
    a.install = (if pass x then (mixedDraft m s w).candidate
      else if observed w x.second = recount w then (stage .pair none w).candidate else none) ∧
    ∀ c ∈ a.install, ∃ t, c = snapshot w t := by
  let w := x.entry.window
  obtain ⟨t,ht⟩ := draft_exact m s h x.entry
  obtain ⟨u,hu⟩ := staged .pair none initial w x.entry.authorized
  change (mixedDraft m s w).candidate = _ at ht
  have cnt : signedCount w = recount w := rfl
  simp only [attempt,expected,show x.entry.window = w from rfl,ht,hu,observed_eq,cnt,
    Option.some.injEq,show (observed w x.first = recount w ∧ w.last.veto = false) = pass x from rfl]
  by_cases p : pass x
  · rw [restore w t x.first p.1]
    simp [p,mark,snapshot]
  · by_cases q : observed w x.second = recount w
    · rw [restore w u x.second q]
      simp [p,q,mark,snapshot]
    · simp [p,q,mark]

theorem resources (m : Mode) (s : Option Cache) (h : Safe s) (x : Trial) :
    let a := attempt m s x
    let w := x.entry.window
    let d := mixedDraft m s w
    a.reports.length ≤ 16 ∧ Schedule.words a.reports ≤ 32 ∧
    checks a.reports ≤ (if w.last.checkCredit then 1 else 0) ∧
    (a.reports.drop d.reports.length).map Report.block =
      List.replicate (if pass x then 0 else 8) (some (original,2)) := by
  let e := x.entry
  let w := e.window
  let d := mixedDraft m s w
  let retryReports := (stage .pair none w).reports
  have cap := mixed_resources m s h (force e true)
  have both := (veto_recount m s (force e true) rfl).2.2.2.2.2.1
  rw [sameDraft] at both
  dsimp only at cap
  rw [both] at cap
  change (d.reports ++ retryReports).length ≤ 16 ∧
    Schedule.words (d.reports ++ retryReports) ≤ 32 ∧
    checks (d.reports ++ retryReports) ≤ (if w.last.checkCredit then 1 else 0) at cap
  have exactRetry : retryReports.map Report.block = _ := recovery_blocks w e.authorized
  have reports : (attempt m s x).reports =
      if pass x then d.reports else d.reports ++ retryReports := by
    obtain ⟨t,ht⟩ := draft_exact m s h x.entry
    simp only [attempt,ht,observed_eq,Option.some.injEq]
    split
    · exact (ite_eq_left (by assumption : pass x)).symm
    · exact (ite_eq_right (by assumption : ¬pass x)).symm
  dsimp only
  rw [reports]
  change _ ∧ _ ∧ _ ∧ (List.map Report.block (List.drop d.reports.length _)) = _
  split
  · simp only [Schedule.words,checks,List.filter_append,List.length_append,List.map_append,
      List.sum_append] at cap ⊢
    exact ⟨by omega,by omega,Nat.le_trans (Nat.le_add_right ..) cap.2.2,by simp⟩
  · exact ⟨cap.1,cap.2.1,cap.2.2,by simp [exactRetry]⟩

/-- The specification stops on the first unpublishable count, independently
of the cache and of the selected block policy. -/
def history : List Command → List Mark
  | [] => []
  | .suspend :: xs => .clear :: history xs
  | .submit x :: xs =>
    expected x :: (if expected x = .refuse then [] else history xs)

theorem refusal (m : Mode) (s : Option Cache) (h : Safe s) (x : Trial)
    (bad : ¬pass x) (again : observed x.entry.window x.second ≠ recount x.entry.window)
    (xs : List Command) :
    run m s (.submit x :: xs) = ⟨s,true,[some (attempt m s x)]⟩ ∧
    (run m s (.submit x :: xs)).published = [] := by
  have no := (attempt_exact m s h x).2.2.2.1
  simp only [ite_eq_right bad,ite_eq_right again] at no
  simp [run,no,Run.published]

private theorem installed_safe {m : Mode} {s : Option Cache} {x : Trial} {c : Cache}
    (h : Safe s) (a : (attempt m s x).install = some c) : Safe (some c) := by
  obtain ⟨t,ht⟩ := (attempt_exact m s h x).2.2.2.2 c a
  intro c' hc
  cases Option.some.inj hc
  exact ⟨_,t,ht⟩

/-- Even after an arbitrary successful prefix (including clears), the
failed request adds only a private audit row. -/
theorem rollback (m : Mode) (s : Option Cache) (h : Safe s) (xs ys : List Command)
    (x : Trial) (bad : ¬pass x) (again : observed x.entry.window x.second ≠ recount x.entry.window)
    (live : (run m s xs).stopped = false) :
    let before := run m s xs
    run m s (xs ++ .submit x :: ys) =
      ⟨before.slot,true,before.rows ++ [some (attempt m before.slot x)]⟩ := by
  induction xs generalizing s with
  | nil => exact (refusal m s h x bad again ys).1
  | cons cmd xs ih =>
    cases cmd with
    | suspend => simp only [List.cons_append,run,ih none initial live,Run.prepend]
    | submit y =>
      cases a : (attempt m s y).install with
      | none => simp [run,a] at live
      | some c =>
        simp only [run,a,Run.prepend] at live
        simp only [List.cons_append,run,a,ih (some c) (installed_safe h a) live,Run.prepend]

theorem run_exact (m : Mode) (s : Option Cache) (h : Safe s) (xs : List Command) :
    let r := run m s xs
    r.rows.map mark = history xs ∧ Safe r.slot ∧
    (r.stopped = true ↔ Mark.refuse ∈ history xs) := by
  induction xs generalizing s with
  | nil => simp [run,history,h]
  | cons cmd xs ih =>
    cases cmd with
    | suspend =>
      obtain ⟨trace,safe,stop⟩ := ih none initial
      simp [run,history,Run.prepend,mark,trace,safe,stop]
    | submit x =>
      have eq := (attempt_exact m s h x).1
      cases a : (attempt m s x).install with
      | none =>
        have e : expected x = .refuse := by rw [← eq,mark,a]
        simp [run,a,history,e,mark,h]
      | some c =>
        have e : expected x = .publish c.count (attempt m s x).second.isSome := by
          rw [← eq,mark,a]
        have next := installed_safe h a
        obtain ⟨trace,safe,stop⟩ := ih (some c) next
        simp [run,a,history,e,mark,Run.prepend,trace,safe,stop]

theorem terminal (m : Mode) (s : Option Cache) (xs ys : List Command)
    (stop : (run m s xs).stopped = true) :
    run m s (xs ++ ys) = run m s xs := by
  induction xs generalizing s with
  | nil => simp [run] at stop
  | cons cmd xs ih =>
    cases cmd with
    | suspend => simp only [List.cons_append,run,ih none stop]
    | submit x =>
      cases a : (attempt m s x).install with
      | none => simp [run,a]
      | some c =>
        simp only [run,a,Run.prepend] at stop
        simp only [List.cons_append,run,a,ih (some c) stop]

/-- Compare numeric outputs to the original signed windows, omitting
suspensions and ending immediately before the first double failure. -/
def counts : List Command → List Nat
  | [] => []
  | .suspend :: xs => counts xs
  | .submit x :: xs =>
    if pass x ∨ observed x.entry.window x.second = recount x.entry.window then
      recount x.entry.window :: counts xs
    else []

private def output : Mark → Option Nat
  | .publish n _ => some n
  | _ => none

theorem committed_prefix (m : Mode) (s : Option Cache) (h : Safe s) (xs : List Command) :
    (run m s xs).published = counts xs := by
  have view (r : Run) : r.published = (r.rows.map mark).filterMap output := by
    rw [List.filterMap_map]
    unfold Run.published
    apply congrArg (fun f => r.rows.filterMap f)
    funext a
    cases a with
    | none => rfl
    | some t => cases eq : t.install <;> simp [Function.comp,mark,eq,output]
  rw [view,(run_exact m s h xs).1]
  induction xs with
  | nil => rfl
  | cons cmd xs ih =>
    cases cmd with
    | suspend => simp [history,counts,List.filterMap_cons,output,ih]
    | submit x =>
      by_cases p : pass x
      · simp [history,counts,expected,p,output,ih]
      · by_cases q : observed x.entry.window x.second = recount x.entry.window <;>
          simp [history,counts,expected,p,q,output,ih]

def calls (r : Run) := (r.rows.flatMap fun row => row.toList.flatMap Attempt.reports)

theorem run_bounds (m : Mode) (s : Option Cache) (h : Safe s) (xs : List Command) :
    let r := run m s xs
    r.rows.length ≤ xs.length ∧ (calls r).length ≤ 16 * r.rows.length ∧
    Schedule.words (calls r) ≤ 32 * r.rows.length ∧ checks (calls r) ≤ r.rows.length := by
  induction xs generalizing s with
  | nil => simp [run,calls,Schedule.words,checks]
  | cons cmd xs ih =>
    cases cmd with
    | suspend =>
      have b := ih none initial
      simp only [run,Run.prepend,calls,List.length_cons,List.flatMap_cons,Option.toList_none,
        List.flatMap_nil,List.nil_append] at b ⊢
      omega
    | submit x =>
      obtain ⟨len,words,credit,_⟩ := resources m s h x
      have cap : checks (attempt m s x).reports ≤ 1 := Nat.le_trans credit (by split <;> decide)
      cases e : (attempt m s x).install with
      | none => simp [run,e,calls,len,words,cap]
      | some c =>
        have next := installed_safe h e
        have b := ih (some c) next
        simp [run,e,Run.prepend,calls,Schedule.words,checks] at len words cap b ⊢
        omega

/-- Only mode-dependent work can change the ranking, since every
policy pays the same setup, count checks, retry transitions and publications. -/
theorem break_even (p : Rates) (xs : List Command) :
    let a := run .adaptive none xs
    let c := run .compact none xs
    let r := run .rolling none xs
    total p .adaptive a < min (total p .compact c) (total p .rolling r) ↔
      scans p .adaptive a < min (scans p .compact c) (scans p .rolling r) := by
  simp only [total,(run_exact _ none initial xs).1]
  omega

end AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
