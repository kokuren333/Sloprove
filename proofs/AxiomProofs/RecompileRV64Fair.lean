import AxiomLang.RecompileRV64Fair
import AxiomProofs.RecompileRV64Rolling

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair

abbrev Counters := Bool → Nat

/-- Ghost counters use only publications and readiness, never dispatch tags. -/
def mark (g : Counters) (job ready : Bool) : Counters :=
  fun t => if t = job then 0 else if ready then g t + 1 else 0

def observeWait (g : Counters) (e : Publication) := mark g e.job e.contested

def ord (s : System) : Counters := fun t => (s.line t).cursor

def bump (i : Counters) (job : Bool) : Counters :=
  fun t => if t = job then i t + 1 else i t

structure Aligned (d : Dispatch) (g : Counters) : Prop where
  exactPeer : g (!d.job) = d.waited
  below : d.waited < 2
  remaining : d.left ≤ 3
  reset : d.left = 0 → d.waited = 0

structure Inv (s : System) (g : Counters) : Prop where
  aligned : Aligned s.active g
  bound : ∀ t, g t ≤ 2
  empty : ∀ t, (s.line t).depth = 0 → g t = 0
  cursors : ∀ t, (s.line t).cursor ≤ (s.line t).released
  capacity : ∀ t, (s.line t).released ≤ 16
  safe : ∀ t, Rolling.Safe (s.line t).cache

theorem initial : Inv {} (fun _ => 0) := by
  constructor
  · exact ⟨rfl, by decide, by decide, fun _ => rfl⟩
  · intro t; decide
  · exact fun _ _ => rfl
  · intro t; cases t <;> exact Nat.le_refl _
  · intro t; cases t <;> decide
  · intro t; cases t <;> exact Rolling.initial

private theorem get_put (s : System) (t u : Bool) (l : Line) :
    (s.put t l).line u = if u = t then l else s.line u := by
  cases t <;> cases u <;> rfl

private theorem get_active (s : System) (d : Dispatch) (u : Bool) :
    ({ s with active := d } : System).line u = s.line u := by rfl

private theorem put_active (s : System) (t : Bool) (l : Line) :
    (s.put t l).active = s.active := by cases t <;> rfl

private theorem released {s : System} {g : Counters} (h : Inv s g) (t : Bool) :
    Inv (release s t) g ∧ ord (release s t) = ord s ∧
    ∀ u, (s.line u).released ≤ ((release s t).line u).released := by
  dsimp only [release]
  split
  · rename_i limit
    refine ⟨⟨by rw [put_active]; exact h.aligned, h.bound, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro u
      intro he
      apply h.empty u
      rw [get_put] at he
      unfold Line.depth at he ⊢
      split at he
      · subst u; dsimp at he; omega
      · exact he
    · intro u
      rw [get_put]
      split
      · subst u; exact Nat.le.step (h.cursors _)
      · exact h.cursors _
    · intro u
      rw [get_put]
      split
      · exact limit
      · exact h.capacity _
    · intro u
      rw [get_put]
      split <;> exact h.safe _
    · funext u
      simp only [ord, get_put]
      split
      · subst u; rfl
      · rfl
    · intro u
      rw [get_put]
      split
      · subst u; exact Nat.le_succ _
      · exact Nat.le_refl _
  · exact ⟨h,rfl,fun _ => Nat.le_refl _⟩

private theorem grant_bound (q : Quantum) (n : Nat) : 1 ≤ grant q n ∧ grant q n ≤ 4 := by
  cases q <;> simp [grant]
  split <;> first | decide | split <;> decide

private theorem dispatch {s : System} {g : Counters} (h : Inv s g) (q : Quantum)
    (t : Bool) (chosen : t = pick s) (depth : Nat) :
    let p := plan q s.active t depth
    let f := mark g t (decide (0 < depth))
    p.waited = f (!t) ∧ p.waited ≤ 2 ∧ Aligned p.next f := by
  have fresh : s.active.left = 0 ∨ s.active.job ≠ t → g (!t) = 0 := by
    intro hf
    by_cases e : s.active.job = t
    · rw [← e, h.aligned.exactPeer, h.aligned.reset (hf.resolve_right (fun ne => ne e))]
    · have z : (s.line s.active.job).depth = 0 := by
        by_cases ne : (s.line s.active.job).depth = 0
        · exact ne
        · exact False.elim (e (by simpa [pick, ne] using chosen.symm))
      rw [chosen, pick, ite_eq_left z, Bool.not_not]
      exact h.empty _ z
  have base : (if s.active.left = 0 ∨ s.active.job ≠ t then 0 else s.active.waited) =
      g (!t) := by
    split
    · exact (fresh ‹_›).symm
    · rename_i hf
      have eq : s.active.job = t := by simpa using (not_or.mp hf).2
      rw [← eq, h.aligned.exactPeer]
  have small : g (!t) < 2 := by
    rw [← base]
    split
    · decide
    · exact h.aligned.below
  have neg : (!t) ≠ t := by cases t <;> decide
  have left : (if s.active.left = 0 ∨ s.active.job ≠ t then grant q depth
      else s.active.left) - 1 ≤ 3 := by
    have := (grant_bound q depth).2
    have := h.aligned.remaining
    split <;> omega
  have eq : (plan q s.active t depth).waited = mark g t (decide (0 < depth)) (!t) := by
    simp only [plan, base, mark, ite_eq_right neg, decide_eq_true_eq]
    cases depth <;> simp
  have bound : mark g t (decide (0 < depth)) (!t) ≤ 2 := by
    simp only [mark, ite_eq_right neg]
    split <;> omega
  refine ⟨eq, eq.symm ▸ bound, ?_⟩
  have le : (plan q s.active t depth).waited ≤ 2 := by omega
  suffices ∀ n w : Nat, n ≤ 3 → w ≤ 2 → w = mark g t (decide (0 < depth)) (!t) →
      Aligned (if n = 0 ∨ w = 2 then ⟨!t,0,0⟩ else Dispatch.mk t n w)
        (mark g t (decide (0 < depth))) from this _ _ left le eq
  intro n w hn hw he
  split
  · exact ⟨by simp [mark], by simp, by simp, fun _ => rfl⟩
  · exact ⟨he.symm, by dsimp; omega, hn, by dsimp; omega⟩

def Correct (bank : Table) (i g : Counters) (e : Publication) : Prop :=
  let w := (bank e.job e.ordinal).window
  e.ordinal = i e.job ∧ e.ordinal < 16 ∧
  e.waited = observeWait g e (!e.job) ∧ e.waited ≤ 2 ∧
  e.result.published = [Rolling.recount w] ∧
  e.result.reports.length ≤ 16 ∧ Schedule.words e.result.reports ≤ 32

private def Step (bank : Table) (s : System) (g : Counters)
    (r : System × Option Publication) : Prop :=
  (∀ u, (s.line u).released ≤ (r.1.line u).released) ∧
  match r.2 with
  | none => Inv r.1 g ∧ ord r.1 = ord s
  | some e => Inv r.1 (observeWait g e) ∧ ord r.1 = bump (ord s) e.job ∧
      Correct bank (ord s) g e ∧ e.contested = decide (0 < (s.line (!e.job)).depth)

private theorem peer {u t : Bool} (h : u ≠ t) : u = !t := by
  cases t <;> cases u <;> simp_all

private theorem service (bank : Table) (q : Quantum) {s : System} {g : Counters}
    (h : Inv s g) (t : Bool) (chosen : t = pick s) (ready : (s.line t).depth ≠ 0) :
    let r := serveWindow bank q s t
    Step bank s g (r.1, some r.2) := by
  let l := s.line t
  let a := bank t l.cursor
  let o := execute .rolling l.cache a.window
  let depth := (s.line (!t)).depth
  let p := plan q s.active t depth
  let f := mark g t (decide (0 < depth))
  let l' : Line := { l with cursor := l.cursor + 1, cache := o.next }
  let s' := { s.put t l' with active := p.next }
  have get (u : Bool) : s'.line u = if u = t then l' else s.line u := by
    unfold s'
    rw [get_active, get_put]
  have rel (u : Bool) : (s'.line u).released = (s.line u).released := by
    rw [get]
    split
    · subst u; rfl
    · rfl
  have lt : l.cursor < l.released := by
    change l.released - l.cursor ≠ 0 at ready
    omega
  obtain ⟨eq,limit,align⟩ := dispatch h q t chosen depth
  obtain ⟨out,safe⟩ := Rolling.execute_sound .rolling l.cache (h.safe t) a.window
  have ok : Inv s' f := by
    refine ⟨align, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      by_cases e : u = t
      · simp [f, mark, e]
      · unfold f
        rw [peer e, ← eq]
        exact limit
    · intro u he
      by_cases e : u = t
      · simp [f, mark, e]
      · rw [get, ite_eq_right e, peer e] at he
        change depth = 0 at he
        simp [f, mark, he]
    · intro u
      rw [get]
      split
      · exact lt
      · exact h.cursors _
    · intro u
      rw [rel]
      exact h.capacity _
    · intro u
      rw [get]
      split
      · exact safe
      · exact h.safe _
  refine ⟨fun u => Nat.le_of_eq (rel u).symm, ok, ?_, ?_, rfl⟩
  · change ord s' = bump (ord s) t
    funext u
    simp only [ord, bump, get]
    split
    · subst u; rfl
    · rfl
  · refine ⟨rfl, Nat.lt_of_lt_of_le lt (h.capacity t), eq, limit, ?_,
      Rolling.budget .., Rolling.body_budget ..⟩
    rw [Rolling.output, ite_eq_left a.authorized] at out
    exact out

private theorem step (bank : Table) (q : Quantum) {s : System} {g : Counters}
    (h : Inv s g) (c : Action) : Step bank s g (tick bank q s c) := by
  cases c with
  | arrive t =>
    obtain ⟨inv,eq,rel⟩ := released h t
    exact ⟨rel,inv,eq⟩
  | pause => exact ⟨fun _ => Nat.le_refl _,h,rfl⟩
  | poll =>
    dsimp only [tick]
    split
    · exact ⟨fun _ => Nat.le_refl _,h,rfl⟩
    · exact service bank q h _ rfl ‹_›

/-- Audit every occurrence against the original FIFO index and the running
global history. At the end the reconstructed cursors must match the system. -/
def Audit (bank : Table) (last : Counters) : Counters → Counters → List Publication → Prop
  | i, _, [] => last = i
  | i, g, e :: es => Correct bank i g e ∧
      Audit bank last (bump i e.job) (observeWait g e) es

theorem local_refines_global (bank : Table) (q : Quantum) (cs : List Action)
    {s : System} {g : Counters} (h : Inv s g) :
    let r := run bank q s cs
    Inv r.1 (r.2.foldl observeWait g) ∧ Audit bank (ord r.1) (ord s) g r.2 := by
  induction cs generalizing s g with
  | nil => exact ⟨h,rfl⟩
  | cons c cs ih =>
    have hs := (step bank q h c).2
    dsimp only [run]
    cases he : (tick bank q s c).2 with
    | none =>
      rw [he] at hs
      obtain ⟨inv,eq⟩ := hs
      rw [← eq]
      exact ih inv
    | some e =>
      rw [he] at hs
      obtain ⟨inv,eq,ok,_⟩ := hs
      obtain ⟨tail,audit⟩ := ih inv
      rw [eq] at audit
      exact ⟨tail,ok,audit⟩

/-- Apply on any suffix starting with a ready head. Suspensions and
new releases cannot erase previously accumulated peer publications. -/
theorem late_arrival_bound (bank : Table) (q : Quantum) (cs : List Action)
    {s : System} {g : Counters} (h : Inv s g) (t : Bool) (ready : 0 < (s.line t).depth)
    (miss : ∀ e ∈ (run bank q s cs).2, e.job ≠ t) :
    g t + (run bank q s cs).2.length ≤ 2 := by
  induction cs generalizing s g with
  | nil => exact h.bound t
  | cons c cs ih =>
    have ⟨rel,hs⟩ := step bank q h c
    have still (eq : ord (tick bank q s c).1 t = ord s t) :
        0 < ((tick bank q s c).1.line t).depth := by
      have := rel t
      unfold ord at eq
      unfold Line.depth at ready ⊢
      omega
    dsimp only [run] at miss ⊢
    cases he : (tick bank q s c).2 with
    | none =>
      rw [he] at hs miss
      obtain ⟨inv,eq⟩ := hs
      exact ih inv (still (congrFun eq t)) miss
    | some e =>
      rw [he] at hs miss
      obtain ⟨inv,eq,_,contested⟩ := hs
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons,
        List.length_cons] at miss ⊢
      have ne := miss e (Or.inl rfl)
      have same := congrFun eq t
      have diff := Ne.symm ne
      simp only [bump, ite_eq_right diff] at same
      have bound := ih inv (still same) (fun p hp => miss p (Or.inr hp))
      rw [← peer diff, decide_eq_true ready] at contested
      simp only [observeWait, mark, ite_eq_right diff, contested, ↓reduceIte] at bound
      omega

theorem idle_iff (bank : Table) (q : Quantum) (s : System) :
    (tick bank q s .poll).2 = none ↔ s.drained = true := by
  cases job : s.active.job <;>
    by_cases a : s.a.depth = 0 <;> by_cases b : s.b.depth = 0 <;>
      simp [tick, pick, job, System.line, System.drained, a, b]

/-- At a veto the staged result has no public effect. The only scheduler
update uses the recovered count, spending one ordinal and one wait sample. -/
theorem retry_preserves_wait (bank : Table) (q : Quantum) (s : System) (t : Bool)
    (g : Counters) (veto : (bank t (ord s t)).window.last.veto = true) :
    let l := s.line t
    let w := (bank t l.cursor).window
    let trial := commit l.cache (stage .rolling l.cache w) w.last.veto
    let r := serveWindow bank q s t
    trial.published = [] ∧ s.put t { l with cache := trial.next } = s ∧
    r.2.result.published = [Rolling.recount w] ∧ r.2.result.recovered = true ∧
    r.2.result.reports = (stage .rolling l.cache w).reports ++ (stage .pair none w).reports ∧
    ord r.1 t = ord s t + 1 ∧ r.1.line (!t) = s.line (!t) ∧
    observeWait g r.2 (!t) = (if 0 < (s.line (!t)).depth then g (!t) + 1 else 0) := by
  let l := s.line t
  let a := bank t l.cursor
  obtain ⟨out,recov,reports,_⟩ := Rolling.retry_exactly_once .rolling l.cache a.window
    a.authorized veto
  unfold ord at veto
  dsimp only
  refine ⟨?_,?_,out,recov,reports,?_,?_,?_⟩
  · rw [veto]; rfl
  · rw [veto]; cases t <;> rfl
  · cases t <;> rfl
  · cases t <;> rfl
  · cases t <;> simp [observeWait, mark, serveWindow]

/-- The guard can bind even though the peer was absent at dispatch entry. -/
theorem wait_two (bank : Table) :
    let s := (run bank .fair {} [.arrive false,.arrive false,.arrive false,
      .poll,.arrive true]).1
    0 < s.b.depth ∧
      ((run bank .fair s [.poll,.pause,.poll]).2.map fun e => (e.job,e.waited)) =
        [(false,1),(false,2)] := by
  simp [run, tick, release, pick, serveWindow, System.line, System.put, Line.depth, plan, grant]

private theorem count (bank : Table) (last i g : Counters) (es : List Publication)
    (h : Audit bank last i g es) :
    i false + i true + es.length = last false + last true := by
  induction es generalizing i g with
  | nil =>
    change last = i at h
    simp [h]
  | cons e es ih =>
    rw [Audit] at h
    have tail := ih _ _ h.2
    cases job : e.job <;> simp [bump, job] at tail <;> simp only [List.length_cons] <;> omega

theorem publication_budget (bank : Table) (q : Quantum) (cs : List Action) :
    let r := run bank q {} cs
    r.2.length = r.1.a.cursor + r.1.b.cursor ∧ r.2.length ≤ 32 := by
  obtain ⟨ok,audit⟩ := local_refines_global bank q cs initial
  have eq := count _ _ _ _ _ audit
  simp only [ord, System.line, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at eq
  refine ⟨eq, ?_⟩
  rw [eq]
  exact Nat.add_le_add (Nat.le_trans (ok.cursors false) (ok.capacity false))
    (Nat.le_trans (ok.cursors true) (ok.capacity true))

end AxiomProofs.Recompile.RV64.Adaptive.Schedule.Resume.Fair
