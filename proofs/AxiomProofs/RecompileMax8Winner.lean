import AxiomLang.RecompileMax8Winner
import AxiomProofs.RecompileMax8Select

open Recompile.Max8 Recompile.Max8.Winner

namespace AxiomProofs.Recompile.Max8.Winner

variable {xs : Array Int32} {lo hi : Nat} {p : Point}

/-- The same update works for the serial fold and for a surviving cached maximum. -/
theorem append_exact (w : Rightmost xs lo hi p) (h : hi < xs.size) :
    ∃ q, appendVM xs p hi = some q ∧ Rightmost xs lo (hi + 1) q := by
  have left := w.left
  have right := w.right
  simp only [appendVM, Array.getElem?_eq_getElem h, Option.bind_eq_bind, Option.bind_some,
    Select.joinVM_exact, pure, Option.some.injEq, exists_eq_left']
  by_cases le : p.value ≤ xs[hi].toInt
  · rw [Int.max_eq_right le, ite_eq_left rfl]
    refine ⟨h, by dsimp; omega, Nat.lt_succ_self _, rfl, ?_, ?_⟩
    · intro i l u
      dsimp
      by_cases eq : i = hi
      · subst i; exact Int.le_refl _
      exact Int.le_trans (w.upper i l (by omega)) le
    · intro i l u
      dsimp at l
      omega
  · have lt : xs[hi].toInt < p.value := by omega
    rw [Int.max_eq_left (by omega), ite_eq_right (by omega)]
    refine ⟨h, left, by dsimp; omega, w.attained, ?_, ?_⟩
    · intro i l u
      by_cases eq : i = hi
      · subst i; exact Int.le_of_lt lt
      exact w.upper i l (by omega)
    · intro i l u
      by_cases eq : i = hi
      · subst i; exact lt
      exact w.last i l (by omega)

theorem scan_exact (s n : Nat) (h : s + n < xs.size) :
    ∃ q, scan xs s n = some q ∧ Rightmost xs s (s + n + 1) q := by
  induction n with
  | zero =>
    change s < xs.size at h
    rw [scan, Array.getElem?_eq_getElem h, Option.map_some]
    refine ⟨_, rfl, h, Nat.le_refl _, Nat.lt_succ_self _, rfl, ?_, ?_⟩
    · intro i l u
      have eq : i = s := by omega
      subst i; exact Int.le_refl _
    · intro i l u
      dsimp at l
      omega
  | succ n ih =>
    obtain ⟨q, eq, w⟩ := ih (by omega)
    rw [scan, eq, Option.bind_some]
    exact append_exact w h

/-- Connect the index certificate to the original independent full recomputation. -/
theorem reference_exact (s : Nat) (w : Rightmost xs s (s + 8) p) :
    referenceAt xs s = some p.value := by
  obtain ⟨j, eq, upper⟩ := checked_maximum xs s w.valid
  rw [← checked_eq_reference, eq]
  have left := w.left
  have right := w.right
  have rev := upper ⟨p.index - s, by omega⟩
  simp only [Nat.add_sub_of_le left] at rev
  rw [w.attained] at rev
  exact congrArg some (Int.le_antisymm (w.upper _ (by omega) (by omega)) rev)

theorem serial_equiv (s : Nat) (h : s + 8 ≤ xs.size) :
    (scan xs s 7).map Point.value = runVM serial 3 42 2 xs s := by
  obtain ⟨q, eq, w⟩ := scan_exact s 7 h
  rw [eq, runVM_exact, ite_eq_left (by decide), reference_exact s w, Option.map_some]

/-- Expiration means no copy of the old maximum survives in the overlap. -/
theorem expires_iff (e : Entry xs) :
    e.point.index < e.start + 1 ↔
      ∀ i, e.start + 1 ≤ i → (h : i < e.start + 8) →
        (xs[i]'(by have := e.cert.valid; omega)).toInt < e.point.value := by
  constructor
  · intro gone i l u
    exact e.cert.last i (by omega) u
  · intro all
    by_cases keep : e.start + 1 ≤ e.point.index
    · have lt := all e.point.index keep e.cert.right
      rw [e.cert.attained] at lt
      omega
    omega

/-- Forget the index to compare decisions on exactly the same certified window. -/
def forget (e : Entry xs) : Recompile.Max8.Select.Entry xs :=
  ⟨e.start, e.point.value, reference_exact e.start e.cert⟩

theorem conservative_reuse (e : Entry xs) (s reads : Nat)
    (old : Recompile.Max8.Select.choose (some (forget e)) s reads = .reuse e.point.value) :
    choose (some e) s = .reuse e.point := by
  unfold Recompile.Max8.Select.choose at old
  split at old
  next h =>
    simp only at old
    split at old
    next adj =>
      split at old
      next lt =>
        change s = e.start + 1 at adj
        have keep : s ≤ e.point.index := by
          have left := e.cert.left
          by_cases eq : e.start = e.point.index
          · simp only [forget, eq, e.cert.attained] at lt
            omega
          omega
        simp only [choose, ite_eq_left h.1, ite_eq_left adj, ite_eq_left keep]
      contradiction
    contradiction
  contradiction

theorem survivor (e : Entry xs) (keep : e.start + 1 ≤ e.point.index)
    (h : e.start + 1 + 8 ≤ xs.size) :
    ∃ q, appendVM xs e.point (e.start + 1 + 7) = some q ∧
      Rightmost xs (e.start + 1) (e.start + 1 + 8) q := by
  have shared : Rightmost xs (e.start + 1) (e.start + 8) e.point :=
    ⟨e.cert.valid, keep, e.cert.right, e.cert.attained,
      fun i l u => e.cert.upper i (by omega) u, e.cert.last⟩
  exact append_exact shared h

variable (cache : Cache xs) (s : Nat) (b : Grant)

theorem route_fits (r : Route) :
    r.fits b ↔ r ≠ .reject ∧ r.reads ≤ b.reads ∧ 3 ≤ b.slots ∧
      6 * r.joins ≤ b.fuel ∧ 2 ≤ b.live ∧ r.joins ≤ b.comparisons ∧ 1 ≤ b.entries := by
  simp [Route.fits, and_assoc]

theorem rejected (bad : xs.size < s + 8) :
    choose cache s = .reject ∧ step cache s b = none := by
  simp [step, choose, Nat.not_le.mpr bad, Route.fits]

theorem invalidated (e : Entry xs) (gap : s ≠ e.start + 1) :
    step (some e) s b = step (replace xs) s b := by
  by_cases h : s + 8 ≤ xs.size <;> simp [step, choose, gap, replace, h]

theorem execution (ok : (choose cache s).fits b) :
    ∃ q, step cache s b = some q ∧ Rightmost xs s (s + 8) q := by
  simp only [step, ite_eq_left ok]
  by_cases h : s + 8 ≤ xs.size
  · have full : ∃ q, scan xs s serial.gates = some q ∧ Rightmost xs s (s + 8) q :=
      scan_exact s 7 h
    rw [choose.eq_def, ite_eq_left h]
    cases cache with
    | none => exact full
    | some e =>
      by_cases adj : s = e.start + 1
      · subst s
        by_cases keep : e.start + 1 ≤ e.point.index
        · simpa only [ite_true, ite_eq_left keep] using survivor e keep h
        · simpa only [ite_true, ite_eq_right keep] using full
      · simpa only [ite_eq_right adj] using full
  · simp [choose, h, Route.fits] at ok

theorem admission_iff :
    (step cache s b).isSome ↔ (choose cache s).fits b := by
  constructor
  · intro out
    unfold step at out
    dsimp only at out
    split at out
    · assumption
    contradiction
  · intro ok
    obtain ⟨_, eq, _⟩ := execution cache s b ok
    simp [eq]

theorem reuse_iff (e : Entry xs) (h : e.start + 1 + 8 ≤ xs.size)
    (keep : e.start + 1 ≤ e.point.index) :
    (step (some e) (e.start + 1) b).isSome ↔
      1 ≤ b.reads ∧ 3 ≤ b.slots ∧ 6 ≤ b.fuel ∧ 2 ≤ b.live ∧
      1 ≤ b.comparisons ∧ 1 ≤ b.entries := by
  simp [admission_iff, choose, h, keep, route_fits, Route.reads, Route.joins]

theorem fallback_iff (path : choose cache s = .fresh ∨ choose cache s = .expired) :
    (step cache s b).isSome ↔
      8 ≤ b.reads ∧ 3 ≤ b.slots ∧ 42 ≤ b.fuel ∧ 2 ≤ b.live ∧
      7 ≤ b.comparisons ∧ 1 ≤ b.entries := by
  rw [admission_iff]
  rcases path with hr | hr <;>
    simp [hr, route_fits, Route.reads, Route.joins, resources.1, show serial.gates = 7 by decide]

theorem fallback_vm (path : choose cache s = .fresh ∨ choose cache s = .expired) :
    (step cache s b).map Point.value =
      if (choose cache s).fits b then runVM serial 3 42 2 xs s else none := by
  have h : s + 8 ≤ xs.size := by
    by_cases valid : s + 8 ≤ xs.size
    · exact valid
    simp [choose, valid] at path
  rw [← serial_equiv s h]
  rcases path with hr | hr <;> simp only [step, hr] <;> split <;> rfl

theorem published_exact (q : Point) (out : step cache s b = some q) :
    Rightmost xs s (s + 8) q := by
  obtain ⟨p, eq, w⟩ := execution cache s b ((admission_iff cache s b).mp (by simp [out]))
  rw [eq] at out
  cases out
  exact w

theorem step_exact :
    (step cache s b).map Point.value =
      if (choose cache s).fits b then referenceAt xs s else none := by
  split
  next ok =>
    obtain ⟨q, eq, w⟩ := execution cache s b ok
    rw [eq, Option.map_some, reference_exact s w]
  next denied => simp [step, denied]

def advance : Cache xs :=
  retain s (step cache s b) (published_exact cache s b)

theorem publication :
    (advance cache s b).map Entry.point = step cache s b := by
  unfold advance retain
  split <;> symm <;> assumption

theorem preserved (e : Entry xs) (out : advance cache s b = some e) :
    e.start = s ∧ Rightmost xs s (s + 8) e.point ∧ referenceAt xs s = some e.point.value := by
  have eq := publication cache s b
  rw [out, Option.map_some] at eq
  have w := published_exact cache s b _ eq.symm
  refine ⟨?_, w, reference_exact s w⟩
  unfold advance retain at out
  split at out
  · contradiction
  · cases out; rfl

theorem cleared (denied : ¬ (choose cache s).fits b) :
    advance cache s b = none := by
  have eq := publication cache s b
  simp [step, denied] at eq
  exact eq

def full : Grant := ⟨⟨8,3,42,2⟩,7,1⟩

theorem funded :
    (step cache s full).map Point.value = referenceAt xs s := by
  rw [step_exact]
  by_cases h : s + 8 ≤ xs.size
  · have ok : (choose cache s).fits full := by
      rw [choose.eq_def, ite_eq_left h]
      split
      · decide
      · split
        · split
          · rfl
          · decide
        · decide
    rw [ite_eq_left ok]
  · simp [referenceAt, window, h]

def trace (cache : Cache xs) : List Nat → List (Option Int)
  | [] => []
  | i :: rest =>
    let next := advance cache i full
    (next.map Entry.point).map Point.value :: trace next rest

theorem trace_exact (starts : List Nat) :
    trace cache starts = starts.map (referenceAt xs) := by
  induction starts generalizing cache with
  | nil => rfl
  | cons i rest ih =>
    rw [trace, publication, funded, ih, List.map_cons]

end AxiomProofs.Recompile.Max8.Winner
