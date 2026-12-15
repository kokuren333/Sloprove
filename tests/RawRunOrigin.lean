import AxiomVM.SessionEntry
import AxiomProofs.Entry

namespace RawRunOrigin
open AxiomLang AxiomVM AxiomVM.Kernel

/-- Relate the actual admitted state and the entire result to one
    elaboration of the submitted Raw. This covers fresh entry only. -/
theorem origin {r : Raw} {s : BootSession} (h : sessionBootRaw r = some s) :
    ∃ (e : Expr [] .int) (code : List Instr),
      checkClosedWeighted sessionCap .int r = some e ∧
      HasType [] r .int ∧ r.weight ≤ sessionCap ∧ e.erase = r ∧
      compile e = some code ∧ s.rs.st = artifactState code ∧
      ∀ q t b, sessionRunRaw q t b r = some (runBudget q t b (artifactState code)) := by
  have ha := h
  unfold sessionBootRaw sessionBootRawAt at h
  cases he : checkClosedWeighted sessionCap .int r with
  | none => simp [he] at h
  | some e =>
    cases hc : compile e with
    | none => simp [he, hc] at h
    | some code =>
      obtain ⟨ht, hw, herase, _⟩ := checkClosedWeighted_some he
      have hb : bootSession (artifactState code) = some s := by
        simpa [he, hc] using h
      have hs : s.rs.st = artifactState code := by
        unfold bootSession at hb
        split at hb
        · cases hb
          rfl
        · contradiction
      refine ⟨e, code, rfl, ht, hw, herase, hc, hs, ?_⟩
      intro q t b
      simp [sessionRunRaw, ha, runBootSession, runRestored, hs]

/-- Pin the result even when there is no admitted session. In particular,
    rejection cannot silently turn into a run of a default program. -/
theorem exactRun (r : Raw) (q t b : Nat) :
    sessionRunRaw q t b r =
      ((checkClosedWeighted sessionCap .int r).bind compile).map
        (fun code => runBudget q t b (artifactState code)) := by
  cases h : sessionBootRaw r with
  | none =>
    have hn := sessionBootRawAt_isSome_iff_accepts (cap := sessionCap) (raw := r)
    rw [← sessionBootRaw, h] at hn
    unfold acceptsAtCap at hn
    cases hc : (checkClosedWeighted sessionCap .int r).bind compile <;>
      simp [hc, sessionRunRaw, h] at hn ⊢
  | some s =>
    obtain ⟨e, code, he, _, _, _, hc, _, run⟩ := origin h
    simp [he, hc, run]

#print axioms origin
#print axioms exactRun

/-- At quantum one the third instruction changes a pending product into
    a completed signed result, even if one operand is zero. -/
theorem mulCompletion (x y : Int) (h : x.natAbs + y.natAbs ≤ 17) :
    let report := fun b => (sessionRunRaw 1 3 b (.mul (.litInt x) (.litInt y))).map
      (fun p => (p.2, p.1.ready.length, p.1.finished, p.1.trapped))
    report 2 = some (2, 1, [], []) ∧
    report 3 = some (3, 0, [(1, [.int (x*y)])], []) := by
  have w : x.natAbs + 1 + (y.natAbs + 1) + 1 ≤ 20 := by omega
  dsimp only
  rw [exactRun, exactRun]
  simp only [checkClosedWeighted, Raw.weight, sessionCap, w, ite_true]
  exact ⟨rfl, rfl⟩

#print axioms mulCompletion

/-- Exact completion or rejection for the signed literal cases of runAdd. -/
theorem addReport (x y : Int) (t : Nat) :
    (sessionRunRaw 8 (t+1) 64 (.add (.litInt x) (.litInt y))).map
      (fun p => (p.2, p.1.ready, p.1.finished, p.1.trapped)) =
    if x.natAbs + y.natAbs ≤ 17 then some (3, [], [(1, [.int (x+y)])], [])
    else none := by
  rw [exactRun]
  split
  · have w : x.natAbs + 1 + (y.natAbs + 1) + 1 ≤ 20 := by omega
    simp only [checkClosedWeighted, Raw.weight, sessionCap, w, ite_true]
    have idle (st : KernelState) (hr : st.ready = []) (n b : Nat) :
        runBudget 8 n b st = (st, 0) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        cases b with
        | zero => rfl
        | succ k => simp [runBudget, tick, tickUsed, hr, ih]
    let st := artifactState [.pushInt x, .pushInt y, .add]
    have done : runBudget 8 (t+1) 64 st = (tick 8 st, 3) := by
      rw [runBudget]
      rw [idle _ (by rfl)]
      rfl
    change some ((runBudget 8 (t+1) 64 st).2, (runBudget 8 (t+1) 64 st).1.ready,
      (runBudget 8 (t+1) 64 st).1.finished, (runBudget 8 (t+1) 64 st).1.trapped) = _
    rw [done]
    rfl
  · have w : ¬ x.natAbs + 1 + (y.natAbs + 1) + 1 ≤ 20 := by omega
    simp [checkClosedWeighted, Raw.weight, sessionCap, w]

#print axioms addReport

end RawRunOrigin

namespace RawRunOrigin
open AxiomLang AxiomVM AxiomVM.Kernel

/-- Equal completion reports cannot identify the admitted input or code. -/
theorem swappedReport :
    let a : Raw := .add (.litInt 2) (.litInt 3)
    let b : Raw := .add (.litInt 3) (.litInt 2)
    let image := fun r => (checkClosedWeighted sessionCap .int r).bind compile
    let report := fun r => (sessionRunRaw 2 16 16 r).map (fun p => (p.1.finished, p.2))
    a ≠ b ∧
    image a = some [.pushInt 2, .pushInt 3, .add] ∧
    image b = some [.pushInt 3, .pushInt 2, .add] ∧
    image a ≠ image b ∧
    report a = some ([(1, [.int 5])], 3) ∧ report a = report b := by
  decide

#print axioms swappedReport
end RawRunOrigin

namespace RawRunOrigin
open AxiomLang AxiomVM AxiomVM.Kernel

/-- A fresh Raw run cannot return the zero process limit of direct boot probe 16. -/
theorem rawProcessLimit (r : Raw) (q t b : Nat) (out : KernelState × Nat)
    (h : sessionRunRaw q t b r = some out) : out.1.maxProcesses = 1 := by
  have keep (n fuel : Nat) (st : KernelState) :
      (runBudget q n fuel st).1.maxProcesses = st.maxProcesses := by
    induction n generalizing fuel st with
    | zero => rfl
    | succ n ih =>
      cases fuel with
      | zero => rfl
      | succ k =>
        rw [runBudget]
        exact (ih _ _).trans (tick_spawnBounds _ st).1
  rw [exactRun] at h
  cases hc : (checkClosedWeighted sessionCap .int r).bind compile with
  | none => simp [hc] at h
  | some code =>
    rw [hc] at h
    cases h
    exact keep t b (artifactState code)

#print axioms rawProcessLimit
end RawRunOrigin

namespace RawRunOrigin
open AxiomLang AxiomVM AxiomVM.Kernel

/-- Fresh integer addition and multiplication share an exact admission boundary,
    even if the result cancels or one factor is zero. -/
theorem binaryAdmission (x y : Int) (q t b : Nat) :
    let accepted := decide (x.natAbs + y.natAbs ≤ 17)
    (sessionRunRaw q t b (.add (.litInt x) (.litInt y))).isSome = accepted ∧
    (sessionRunRaw q t b (.mul (.litInt x) (.litInt y))).isSome = accepted := by
  rw [exactRun, exactRun]
  by_cases h : x.natAbs + y.natAbs ≤ 17
  · have w : x.natAbs + 1 + (y.natAbs + 1) + 1 ≤ 20 := by omega
    simp only [checkClosedWeighted, Raw.weight, sessionCap, w, ite_true, decide_eq_true h]
    exact ⟨rfl, rfl⟩
  · have w : ¬ x.natAbs + 1 + (y.natAbs + 1) + 1 ≤ 20 := by omega
    simp [checkClosedWeighted, Raw.weight, sessionCap, w, h]

#print axioms binaryAdmission
end RawRunOrigin

namespace RawRunOrigin
open AxiomLang AxiomVM AxiomVM.Kernel

/-- The signed product in mulCompletion fits the wire format without narrowing. -/
theorem mulWire (x y : Int) (h : x.natAbs + y.natAbs ≤ 17) :
    (x*y).natAbs ≤ 72 ∧ packValue (.int (x*y)) = some (.int64 (x*y)) := by
  have bound : (x*y).natAbs ≤ 72 := by
    rw [Int.natAbs_mul]
    have m := Nat.mul_le_mul h h
    generalize x.natAbs = a, y.natAbs = b at *
    rcases Nat.le_total a b with e | e <;>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e <;>
      simp only [Nat.mul_add, Nat.mul_comm] at m ⊢ <;> omega
  exact ⟨bound, by simp only [packValue, ite_eq_left (show -(2^63) ≤ x*y ∧ x*y < 2^63 by omega)]⟩

#print axioms mulWire
end RawRunOrigin
