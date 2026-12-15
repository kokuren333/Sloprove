import AxiomLang.RecompileRV64PredicateCountReplay
import AxiomProofs.RecompileRV64Predicate
import AxiomProofs.RecompileRV64CountRecovery

open Recompile.Wasm (Bytes)
open Recompile.RV64 Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open Recompile.RV64.Adaptive.Schedule.Resume (fits)
open Recompile.RV64.Adaptive.Schedule.Resume.Fair (acceptWindow)
open AxiomProofs.Recompile.RV64.Adaptive.Rolling
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace AxiomProofs.Recompile.RV64.Predicate.CountReplay

def submitted (x : Trial) : Frame := ⟨x.entry.window,x.first,x.second⟩

def Bound (x : Trial) : Prop :=
  let q := x.entry.window.last
  q.source = original ∧ q.fuel.toNat = 2 ∧ q.live = false ∧ q.offer = some (target,1)

private theorem validate_iff (f : Frame) (x : Trial) :
    validate f = some x ↔ f = submitted x ∧ Bound x := by
  rcases x with ⟨⟨w,hv,hf⟩,a,b⟩
  constructor
  · intro h
    obtain ⟨_,g,rest⟩ := Option.bind_eq_some_iff.mp h
    have ok : fits f.window.last = true ∧ eligible f.window.last = true := by
      apply Decidable.byContradiction
      intro bad
      simp [guard,bad] at g
    have v : valid f.window.last = true := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok.2).1).1
    simp [acceptWindow,v,ok.1] at rest
    rcases f with ⟨u,c,d⟩
    simp at rest
    obtain ⟨rfl,rfl,rfl⟩ := rest
    exact ⟨rfl,(Adaptive.eligible_iff _).mp ok.2⟩
  · rintro ⟨rfl,key⟩
    have elig : eligible w.last = true := (Adaptive.eligible_iff _).mpr key
    simp [validate,submitted,guard,hf,hv,elig,acceptWindow]

private theorem batch_iff (fs : List Frame) (xs : List Trial) :
    fs.mapM validate = some xs ↔ fs = xs.map submitted ∧ ∀ x ∈ xs, Bound x := by
  induction fs generalizing xs with
  | nil => cases xs <;> simp
  | cons f fs ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨rfl,k⟩ := (validate_iff f x).mp hx
      obtain ⟨rfl,tail⟩ := (ih ys).mp hy
      cases Option.some.inj eq
      exact ⟨rfl,List.forall_mem_cons.mpr ⟨k,tail⟩⟩
    · cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.map_cons,List.cons.injEq,List.forall_mem_cons]
        rintro ⟨⟨rfl,rfl⟩,k,tail⟩
        rw [(validate_iff _ x).mpr ⟨rfl,k⟩,(ih xs).mpr ⟨rfl,tail⟩]
        rfl

theorem admission_iff (b : Bytes) (batch : Batch) (xs : List Trial) :
    preflight b batch = some xs ↔
      batch.revision = 1 ∧ b = encode 7 ∧ 0 < xs.length ∧ xs.length ≤ 16 ∧
      32 * xs.length ≤ batch.bodyBudget.toNat ∧ batch.frames = xs.map submitted ∧
      ∀ x ∈ xs, Bound x := by
  have guarded (p : Prop) [Decidable p] (v : Option (List Trial)) :
      (if p then v else none) = some xs ↔ p ∧ v = some xs := by by_cases h : p <;> simp [h]
  simp only [preflight,List.length_take,guarded,build_iff,batch_iff]
  constructor
  · rintro ⟨⟨rev,pos,cap,funded,src,_⟩,eq,all⟩
    have len := congrArg List.length eq
    rw [List.length_map] at len
    exact ⟨rev,src,by omega,by omega,by omega,eq,all⟩
  · rintro ⟨rev,src,pos,cap,funded,eq,all⟩
    rw [eq,List.length_map]
    exact ⟨⟨rev,by omega,by omega,by omega,src,trivial⟩,rfl,all⟩

theorem refused_unchanged (m : Mode) (old : Option Cache) (b : Bytes) (batch : Batch) :
    CountReplay.replay m old b batch = .denied old ↔ preflight b batch = none := by
  cases h : preflight b batch <;> simp [CountReplay.replay,h]

private theorem execution {m : Mode} {old : Option Cache} {b : Bytes} {batch : Batch}
    {r : Run} (h : CountReplay.replay m old b batch = .executed r) :
    ∃ xs, preflight b batch = some xs ∧ r = run m old (xs.map Command.submit) := by
  cases a : preflight b batch with
  | none => simp [CountReplay.replay,a] at h
  | some xs =>
    simp only [CountReplay.replay,a,Outcome.executed.injEq] at h
    exact ⟨xs,rfl,h.symm⟩

/-- Evaluate the typed source directly on the submitted signed samples. -/
def typedCount (e : Test) (f : Frame) :=
  (f.window.samples.filter fun x => e.eval (.cons x.toInt .nil)).length

private theorem prefix_counts (xs : List Trial) :
    let ns := counts (xs.map Command.submit)
    ns = ((xs.map submitted).take ns.length).map (typedCount (comparison 7)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,counts]
    split
    · simp only [List.length_cons,List.take_succ_cons,List.map_cons]
      exact congrArg (List.cons (recount x.entry.window)) ih
    · rfl

theorem published_exact {m : Mode} {old : Option Cache} {b : Bytes} {batch : Batch}
    {r : Run} (safe : Safe old) (h : CountReplay.replay m old b batch = .executed r) :
    ∃ e p, checkIntent b = some e ∧ build b = some p ∧
      (∀ x : Int, e.eval (.cons x .nil) = decide (x < 7)) ∧
      emit p .pair = original ∧ emit p .single = target ∧
      recompile (emit p .pair) false 2 = some (target,1) ∧
      r.published = (batch.frames.take r.published.length).map (typedCount e) ∧
      Safe r.slot ∧ (r.stopped = true ↔ Mark.refuse ∈ r.rows.map mark) := by
  obtain ⟨xs,a,rfl⟩ := execution h
  obtain ⟨_,src,_,_,_,eq,_⟩ := (admission_iff _ _ _).mp a
  have t := checkIntent_iff.mpr ⟨src,rfl⟩
  have p := build_iff.mpr ⟨src,rfl⟩
  obtain ⟨pair,single,cert,_⟩ := accepted_recompile p
  obtain ⟨trace,inv,stop⟩ := run_exact m old safe (xs.map Command.submit)
  refine ⟨_,_,t,p,fun x => (accepted_intent t x).1,pair,single,cert,?_,inv,?_⟩
  · rw [eq,committed_prefix m old safe]
    exact prefix_counts xs
  · rw [trace]
    exact stop

/-- A failed second reading preserves the complete preceding slot. Even
the selector and the private accounting rows ignore the unexecuted suffix. -/
theorem terminal_prefix {old : Option Cache} {b : Bytes} {batch : Batch}
    (m : Mode) (safe : Safe old) (xs ys : List Trial) (x : Trial)
    (a : preflight b batch = some (xs ++ x :: ys))
    (bad : ¬pass x) (again : observed x.entry.window x.second ≠ recount x.entry.window)
    (live : (run m old (xs.map Command.submit)).stopped = false) :
    let before := run m old (xs.map Command.submit)
    let after : Run := ⟨before.slot,true,before.rows ++ [some (attempt m before.slot x)]⟩
    CountReplay.replay m old b batch = .executed after ∧ after.published = before.published := by
  constructor
  · simp only [CountReplay.replay,a,List.map_append,List.map_cons,
      rollback m old safe _ _ x bad again live]
  · have inv := (run_exact m old safe (xs.map Command.submit)).2.1
    have no := (attempt_exact m _ inv x).2.2.2.1
    rw [ite_eq_right bad,ite_eq_right again] at no
    simp [Run.published,no]

theorem resource_bound {m : Mode} {old : Option Cache} {b : Bytes} {batch : Batch}
    {r : Run} (safe : Safe old) (h : CountReplay.replay m old b batch = .executed r) :
    r.rows.length ≤ batch.frames.length ∧ batch.frames.length ≤ 16 ∧
    (calls r).length ≤ 256 ∧ Schedule.words (calls r) ≤ 512 ∧
    Schedule.words (calls r) ≤ batch.bodyBudget.toNat ∧ checks (calls r) ≤ 16 := by
  obtain ⟨xs,a,rfl⟩ := execution h
  obtain ⟨_,_,_,cap,funded,eq,_⟩ := (admission_iff _ _ _).mp a
  obtain ⟨rows,n,words,credit⟩ := run_bounds m old safe (xs.map Command.submit)
  rw [List.length_map] at rows
  rw [eq,List.length_map]
  exact ⟨rows,cap,by omega,by omega,by omega,by omega⟩

private theorem full_counts (xs : List Trial)
    (ok : Mark.refuse ∉ history (xs.map Command.submit)) :
    (counts (xs.map Command.submit)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,history] at ok
    have good : expected x ≠ .refuse := fun e => ok (e ▸ List.mem_cons_self)
    rw [ite_eq_right good] at ok
    have tail := ih (fun mem => ok (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,counts]
    split
    · rw [List.length_cons,tail,List.length_cons]
    · rename_i failed
      exact False.elim (good (by simp [expected,mt Or.inl failed,mt Or.inr failed]))

theorem complete {m : Mode} {old : Option Cache} {b : Bytes} {batch : Batch}
    {r : Run} (safe : Safe old) (h : CountReplay.replay m old b batch = .executed r)
    (ok : r.stopped = false) : r.published.length = batch.frames.length := by
  obtain ⟨xs,a,rfl⟩ := execution h
  obtain ⟨_,_,_,_,_,eq,_⟩ := (admission_iff _ _ _).mp a
  rw [eq,List.length_map,committed_prefix m old safe]
  apply full_counts
  intro bad
  have stop := (run_exact m old safe _).2.2.mpr bad
  simp [ok] at stop

/-- Compare identical admitted work. An additional adaptive setup cost
must be recovered from scan savings against both fixed strategies. -/
theorem break_even (p : CountReplay.Prices) (extra : Nat) {old : Option Cache}
    {b : Bytes} {batch : Batch} {xs : List Trial} (safe : Safe old)
    (a : preflight b batch = some xs) :
    let result := fun m => run m old (xs.map Command.submit)
    (∀ m, CountReplay.replay m old b batch = .executed (result m)) ∧
    (extra + charge p .adaptive batch (result .adaptive) <
      min (charge p .compact batch (result .compact)) (charge p .rolling batch (result .rolling)) ↔
     extra + scans p.rates .adaptive (result .adaptive) <
      min (scans p.rates .compact (result .compact)) (scans p.rates .rolling (result .rolling))) := by
  constructor
  · intro m
    simp only [CountReplay.replay,a]
  · simp only [charge,total,(run_exact _ old safe _).1]
    omega

end AxiomProofs.Recompile.RV64.Predicate.CountReplay
