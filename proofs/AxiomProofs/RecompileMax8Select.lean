import AxiomLang.RecompileMax8Select
import AxiomProofs.RecompileMax8

open Recompile.Max8 Recompile.Max8.Select

namespace AxiomProofs.Recompile.Max8.Select

variable {xs : Array Int32}

private theorem drop_first {x y v : Int} (eq : max x y = v) (lt : x < v) : y = v := by
  rw [Int.max_def] at eq
  split at eq <;> omega

/-- The seven overlapping samples have the same maximum after dropping a smaller head. -/
theorem survivor (e : Entry xs) (h : e.start + 1 + 8 ≤ xs.size)
    (lt : xs[e.start].toInt < e.value) :
    referenceAt xs (e.start + 1) = some (max e.value xs[e.start + 1 + 7].toInt) := by
  have hv := e.valid
  have old : e.start + 8 ≤ xs.size := by omega
  simp only [referenceAt, window, dite_eq_left old, dite_eq_left h, Option.map_some,
    Option.some.injEq, reference, serial, Plan.eval, Int.max_assoc] at hv ⊢
  have keep := drop_first hv lt
  rw [← keep]
  simp only [Int.max_assoc]
  rfl

theorem joinVM_exact (x y : Int) : joinVM x y = some (max x y) := by
  have gate := Pool.run_bits .direct x y 3 0 (by decide)
  change AxiomVM.runEncoded 3 6 _ _ = _ at gate
  rw [joinVM, gate]
  rfl

variable (cache : Cache xs) (s : Nat) (b : Budget)

private theorem reuse_exact (v : Int) (hr : choose cache s b.reads = .reuse v) :
    (xs[s + 7]?.bind fun x => joinVM v x.toInt) = referenceAt xs s := by
  unfold choose at hr
  split at hr
  next h =>
    cases cache with
    | none => contradiction
    | some e =>
      simp only at hr
      split at hr
      next adj =>
        split at hr
        next lt =>
          cases hr
          subst s
          rw [Array.getElem?_eq_getElem (by omega), Option.bind_some, joinVM_exact,
            survivor e h.1 lt]
        contradiction
      contradiction
  contradiction

theorem step_exact :
    step cache s b =
      if (choose cache s b.reads).fits b then referenceAt xs s else none := by
  unfold step
  dsimp only
  cases hr : choose cache s b.reads with
  | reject => simp [Route.fits]
  | fresh | expired =>
    have ok : fits serial 3 42 2 := by decide
    rw [runVM_exact, ite_eq_left ok]
  | reuse v => simp only [reuse_exact cache s b v hr]

theorem rejected (h : xs.size < s + 8) :
    choose cache s b.reads = .reject ∧ step cache s b = none := by
  have bad : ¬s + 8 ≤ xs.size := by omega
  simp [step_exact, choose, bad, Route.fits]

theorem route_fits (r : Route) :
    r.fits b ↔ r ≠ .reject ∧ r.probes + r.inputs ≤ b.reads ∧
      3 ≤ b.slots ∧ r.fuel ≤ b.fuel ∧ 2 ≤ b.live := by
  simp [Route.fits, and_assoc]

theorem invalidated (e : Entry xs) (gap : s ≠ e.start + 1) :
    step (some e) s b = step (replace xs) s b := by
  simp [step_exact, choose, gap, replace]

theorem admission_iff :
    (step cache s b).isSome ↔ (choose cache s b.reads).fits b := by
  by_cases h : s + 8 ≤ xs.size
  · simp [step_exact, referenceAt, window, h]
  · obtain ⟨path, out⟩ := rejected cache s b (by omega)
    simp [path, out, Route.fits]

theorem fallback_iff (r : Route) (path : choose cache s b.reads = r)
    (full : r = .fresh ∨ r = .expired) :
    (step cache s b).isSome ↔
      r.probes + 8 ≤ b.reads ∧ 3 ≤ b.slots ∧ 42 ≤ b.fuel ∧ 2 ≤ b.live := by
  rw [admission_iff, path, route_fits]
  rcases full with rfl | rfl <;> simp [Route.inputs, Route.fuel]

theorem published_exact (v : Int) (out : step cache s b = some v) :
    referenceAt xs s = some v := by
  rw [step_exact] at out
  split at out
  · exact out
  · contradiction

/-- Specialize retention with the publication proof. No reference scan at runtime. -/
def advance : Cache xs :=
  retain s (step cache s b) (published_exact cache s b)

theorem publication :
    (advance cache s b).map Entry.value = step cache s b := by
  unfold advance retain
  split <;> symm <;> assumption

theorem preserved (e : Entry xs) (kept : advance cache s b = some e) :
    e.start = s ∧ referenceAt xs s = some e.value := by
  unfold advance retain at kept
  split at kept
  · contradiction
  · cases kept
    exact ⟨rfl, published_exact cache s b _ (by assumption)⟩

theorem cleared (h : step cache s b = none) : advance cache s b = none := by
  have eq := publication cache s b
  simp [h] at eq
  exact eq

/-- The probe is charged even when there is no grant for execution. -/
theorem bounded :
    let r := choose cache s b.reads
    r.probes ≤ b.reads ∧
    ((step cache s b).isSome → r.probes + r.inputs ≤ b.reads ∧
      3 ≤ b.slots ∧ r.fuel ≤ b.fuel ∧ 2 ≤ b.live) := by
  dsimp only
  constructor
  · unfold choose
    split
    · split
      · exact Nat.zero_le _
      · split
        · split <;> simp [Route.probes] <;> omega
        · exact Nat.zero_le _
    · exact Nat.zero_le _
  · rw [step_exact]
    split
    next ok => exact fun _ => ((route_fits b _).mp ok).2
    simp

theorem funded (reads : 9 ≤ b.reads) (slots : 3 ≤ b.slots)
    (fuel : 42 ≤ b.fuel) (live : 2 ≤ b.live) :
    step cache s b = referenceAt xs s := by
  by_cases h : s + 8 ≤ xs.size
  · have pos : 0 < b.reads := by omega
    have valid : choose cache s b.reads ≠ .reject := by
      rw [choose, dite_eq_left ⟨h, pos⟩]
      split
      · simp
      · split
        · split <;> simp
        · simp
    have ok : (choose cache s b.reads).fits b := by
      rw [route_fits]
      refine ⟨valid, ?_, slots, ?_, live⟩ <;>
        cases choose cache s b.reads <;> simp [Route.probes, Route.inputs, Route.fuel] <;> omega
    rw [step_exact, ite_eq_left ok]
  · rw [(rejected cache s b (by omega)).2]
    simp [referenceAt, window, h]

/-- Each request observes just its own publication, including refusals. -/
def trace (b : Budget) (cache : Cache xs) : List Nat → List (Option Int)
  | [] => []
  | i :: rest =>
    let next := advance cache i b
    next.map Entry.value :: trace b next rest

theorem trace_exact (starts : List Nat) (reads : 9 ≤ b.reads) (slots : 3 ≤ b.slots)
    (fuel : 42 ≤ b.fuel) (live : 2 ≤ b.live) :
    trace b cache starts = starts.map (referenceAt xs) := by
  induction starts generalizing cache with
  | nil => rfl
  | cons i rest ih =>
    rw [trace, publication, funded cache i b reads slots fuel live, ih, List.map_cons]

end AxiomProofs.Recompile.Max8.Select
