import Stream
import AxiomProofs.RecompileRV64

open Recompile Recompile.RV64

namespace Alerts

theorem inferred (k : Int) :
    inferTest k = some (.lt (.var .zero) (.litInt k)) := by rfl

theorem prepared {s : String} {e : Predicate} {m : Mask}
    (h : prepare s = some (e, m)) :
    e = .lt (.var .zero) (.litInt 7) ∧ m = cutoff := by
  unfold prepare at h
  cases hk : decodeCut s with
  | none => simp [hk] at h
  | some k =>
    by_cases he : k = 7
    · subst k
      rw [hk] at h
      change some (.lt (.var .zero) (.litInt 7), cutoff) = some (e, m) at h
      cases h
      exact ⟨rfl, rfl⟩
    · simp [hk, inferred, AxiomLang.Expr.erase, AxiomLang.Var.index, he, guard] at h
      contradiction

theorem accepts_seven {s : String} (h : decodeCut s = some 7) :
    prepare s = some (.lt (.var .zero) (.litInt 7), cutoff) := by
  unfold prepare
  rw [h]
  rfl

theorem refuses_eight {s : String} (h : decodeCut s = some 8) :
    prepare s = none := by
  unfold prepare
  rw [h]
  rfl

example : (inferTest 8).isSome = true := by decide
#guard (prepare "1:i64:bool:x<7").isSome
#guard (prepare "1:i64:bool:x<8").isNone

theorem selected :
    recompile (emit cutoff .pair) false 2 = some (emit cutoff .single, 1) := by
  rw [AxiomProofs.Recompile.RV64.recompile_emit]
  rfl

/-- The generic Meets proof assumes i32. Reduce the two concrete encodings
at this cutoff directly to signed comparison on the full incoming register. -/
theorem block (f : Form) (x t : Reg) :
    exec (emit cutoff f) (cost f) x t =
      some ((if x.toInt < 7 then 1 else 0), if f = .pair then word 7 else t, 0) := by
  have cmp : less x (word 7) = if x.toInt < 7 then 1 else 0 := by
    rw [less, show (word 7).toInt = 7 by decide]
  have pair : emit cutoff .pair = [147,5,112,0,51,37,181,0] := rfl
  have single : emit cutoff .single = [19,37,117,0] := rfl
  cases f <;> simp [pair, single, cost, exec, step,
    show immediate 112 0 = 7 by decide, show immediate 117 0 = 7 by decide, cmp]

theorem typed_block {s : String} {e : Predicate} {m : Mask}
    (h : prepare s = some (e, m)) (f : Form) (x t : Reg) :
    evalTest e x = decide (x.toInt < 7) ∧
    exec (emit m f) (cost f) x t =
      some ((if evalTest e x then 1 else 0), if f = .pair then word 7 else t, 0) := by
  obtain ⟨rfl, rfl⟩ := prepared h
  refine ⟨rfl, ?_⟩
  rw [block]
  simp [evalTest, AxiomLang.Expr.eval, AxiomLang.Var.lookup]

theorem run_count (p : Plan) (scratch : Nat → Reg) (i : Nat) (xs : List Reg) :
    run p scratch i xs = some (count xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.toInt < 7 <;>
      simp [run, block, h, ih, count, Nat.add_comm]

theorem typed_count {s : String} {e : Predicate} {m : Mask}
    (h : prepare s = some (e, m)) (p : Plan) (scratch : Nat → Reg)
    (i : Nat) (xs : List Reg) :
    run p scratch i xs = some (xs.filter (evalTest e)).length := by
  rw [run_count, (prepared h).1]
  rfl

theorem bounded_count (xs : List Reg) (h : xs.length ≤ 64) : count xs ≤ 64 :=
  Nat.le_trans (List.length_filter_le ..) h

theorem charge_bounds (p : Plan) (i n : Nat) :
    n ≤ charge p i n ∧ charge p i n ≤ 2 * n := by
  induction n generalizing i with
  | zero => simp [charge]
  | succ n ih =>
    have := ih (i+1)
    rw [charge]
    cases p.atIndex i <;> simp only [cost] <;> omega

theorem compact_charge (i n : Nat) :
    charge ⟨[.single], by decide, by decide⟩ i n = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [charge, ih]
    simp [Plan.atIndex, cost, Nat.add_comm]

end Alerts
