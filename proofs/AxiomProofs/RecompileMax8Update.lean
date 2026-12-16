import AxiomLang.RecompileMax8Update
import AxiomProofs.RecompileMax8Winner

open Recompile.Max8 Recompile.Max8.Winner Recompile.Max8.Update

namespace AxiomProofs.Recompile.Max8.Update

open Winner

variable {xs : Array Int32} {i : Nat} (v : Int32) (h : i < xs.size)

/-- A disjoint write preserves attainment, the upper bound and strict order after the winner. -/
theorem disjoint (e : Entry xs) (outside : i < e.start ∨ e.start + 8 ≤ i) :
    Rightmost (xs.set i v h) e.start (e.start + 8) e.point := by
  have valid := e.cert.valid
  have left := e.cert.left
  have right := e.cert.right
  refine ⟨by simpa using valid, left, right, ?_, ?_, ?_⟩
  · rw [Array.getElem_set_ne h (by omega) (by omega)]
    exact e.cert.attained
  · intro j l u
    rw [Array.getElem_set_ne h (by omega) (by omega)]
    exact e.cert.upper j l u
  · intro j l u
    rw [Array.getElem_set_ne h (by omega) (by omega)]
    exact e.cert.last j l u

def afterSet (cache : Cache xs) (v : Int32) (h : i < xs.size) : Cache (xs.set i v h) :=
  rebind cache i v h (disjoint v h)

/-- A failed index check returns no successor. A valid edit commits independently
of the next query's grant, even when that query will be denied. -/
def edit (st : State) (i : Nat) (v : Int32) : Option State :=
  if h : i < st.samples.size then some ⟨st.samples.set i v h, afterSet st.cache v h⟩
  else none

theorem accepted (cache : Cache xs) :
    edit ⟨xs,cache⟩ i v = some ⟨xs.set i v h, afterSet cache v h⟩ := by
  simp [edit, h]

theorem refused (st : State) (bad : st.samples.size ≤ i) : edit st i v = none := by
  simp [edit, Nat.not_lt.mpr bad]

variable (e : Entry xs)

theorem retained (outside : i < e.start ∨ e.start + 8 ≤ i) :
    afterSet (some e) v h = some ⟨e.start, e.point, disjoint v h e outside⟩ := by
  simp [afterSet, rebind, outside]

theorem reuse_iff (outside : i < e.start ∨ e.start + 8 ≤ i)
    (valid : e.start + 1 + 8 ≤ xs.size) (keep : e.start + 1 ≤ e.point.index) (b : Grant) :
    (step (afterSet (some e) v h) (e.start + 1) b).isSome ↔
      1 ≤ b.reads ∧ 3 ≤ b.slots ∧ 6 ≤ b.fuel ∧ 2 ≤ b.live ∧
      1 ≤ b.comparisons ∧ 1 ≤ b.entries := by
  rw [retained v h e outside]
  exact Winner.reuse_iff b ⟨e.start, e.point, disjoint v h e outside⟩
    (by simpa using valid) keep

variable (inside : e.start ≤ i ∧ i < e.start + 8) (s : Nat) (b : Grant)

include inside in
theorem invalidated : afterSet (some e) v h = none := by
  have hit : ¬ (i < e.start ∨ e.start + 8 ≤ i) := by omega
  simp [afterSet, rebind, hit]

include inside in
theorem recovery_iff :
    (step (afterSet (some e) v h) s b).isSome ↔
      s + 8 ≤ xs.size ∧ 8 ≤ b.reads ∧ 3 ≤ b.slots ∧ 42 ≤ b.fuel ∧
      2 ≤ b.live ∧ 7 ≤ b.comparisons ∧ 1 ≤ b.entries := by
  rw [invalidated v h e inside]
  by_cases ok : s + 8 ≤ xs.size
  · rw [fallback_iff _ _ _ (Or.inl (by simp [choose, ok])), and_iff_right ok]
  · simp [admission_iff, choose, ok, Route.fits]

include inside in
theorem recovery_vm (ok : s + 8 ≤ xs.size) :
    (step (afterSet (some e) v h) s b).map Point.value =
      if Route.fresh.fits b then runVM serial 3 42 2 (xs.set i v h) s else none := by
  rw [invalidated v h e inside]
  have fresh : choose (replace (xs.set i v h)) s = .fresh := by simp [choose, replace, ok]
  exact (fallback_vm _ _ b (Or.inl fresh)).trans (by rw [fresh])

include inside in
theorem recovery_denied (short : ¬ Route.fresh.fits b) :
    step (afterSet (some e) v h) s b = none ∧
    advance (afterSet (some e) v h) s b = none := by
  rw [invalidated v h e inside]
  have denied : ¬ (choose (xs := xs.set i v h) none s).fits b := by
    unfold choose
    split
    · exact short
    · simp [Route.fits]
  exact ⟨by simp [step, denied], cleared _ _ _ denied⟩

/-- Online replay with the uniform full grant. Only successful requests seed a cache. -/
def replay (st : State) : List Event → List Reply
  | [] => []
  | .write j x :: rest =>
    match edit st j x with
    | none => [.invalidWrite]
    | some next => .updated :: replay next rest
  | .query start :: rest =>
    let next := advance st.cache start full
    .answer ((next.map Entry.point).map Point.value) :: replay ⟨st.samples,next⟩ rest

theorem replay_exact (st : State) (events : List Event) :
    replay st events = referenceTrace st.samples events := by
  induction events generalizing st with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | write j x =>
      by_cases valid : j < st.samples.size <;> simp [replay, referenceTrace, edit, valid, ih]
    | query start => simp only [replay, referenceTrace, publication, funded, ih]

end AxiomProofs.Recompile.Max8.Update
