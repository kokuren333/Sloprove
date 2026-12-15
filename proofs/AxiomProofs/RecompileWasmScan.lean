import AxiomLang.RecompileWasmScan
import AxiomProofs.RecompileWasmMeter

/-! # Complete lifting under a tight leaf budget, including failed reads -/

open Recompile Recompile.Wasm Recompile.Wasm.Wide Recompile.Wasm.Wide.Scan

namespace AxiomProofs.Recompile.Wasm.Wide.Scan

def leaves : List IntSum → Nat
  | [] => 0
  | t :: s => t.adds + 1 + leaves s

def literals : IntSum → Prop
  | .lit v => narrow v
  | .add l r => literals l ∧ literals r

private theorem digit_range {b : UInt8} (h : b.toNat < 128) :
    -64 ≤ sign7 b ∧ sign7 b < 64 := by
  unfold sign7
  split <;> omega

private theorem growth (b : Bytes) (s : List IntSum) {t : IntSum}
    (h : readBody IntSum.lit IntSum.add b s = some t) :
    leaves s ≤ t.adds + 1 ∧ ((∀ u ∈ s, literals u) → literals t) := by
  induction b, s using readBody.induct IntSum.lit IntSum.add with
  | case1 b rest s lo ih =>
    rw [readBody.eq_def] at h
    simp only [lo, ↓reduceIte] at h
    obtain ⟨le, ok⟩ := ih h
    simp only [leaves, IntSum.adds] at le
    have := digit_range lo
    exact ⟨by omega, fun hs => ok (List.forall_mem_cons.mpr
      ⟨by rw [literals, narrow]; omega, hs⟩)⟩
  | case2 b s lo hi tail top ih =>
    simp only [readBody, lo, top, ↓reduceIte] at h
    obtain ⟨le, ok⟩ := ih h
    simp only [leaves, IntSum.adds] at le
    have := digit_range top
    have := b.toNat_lt
    exact ⟨by omega, fun hs => ok (List.forall_mem_cons.mpr
      ⟨by rw [literals, narrow]; omega, hs⟩)⟩
  | case3 b s lo hi tail top => simp [readBody, lo, top] at h
  | case4 b s lo => simp [readBody, lo] at h
  | case5 rest r l s ih =>
    rw [readBody] at h
    obtain ⟨le, ok⟩ := ih h
    simp only [leaves, IntSum.adds, List.forall_mem_cons, literals] at le ok ⊢
    exact ⟨by omega, fun hs => ok ⟨⟨hs.2.1, hs.1⟩, hs.2.2⟩⟩
  | case6 x =>
    rw [readBody] at h
    cases h
    simp [leaves]
  | case7 b s h₁ h₂ h₃ =>
    rw [readBody.eq_def] at h
    split at h <;> first | contradiction | solve_by_elim

theorem read_iff (b : Bytes) (s : List IntSum) (q : Nat) (t : IntSum) :
    (Scan.read b s q).1 = some t ↔
      readBody IntSum.lit IntSum.add b s = some t ∧ t.adds + 1 ≤ leaves s + q := by
  induction b, s using readBody.induct IntSum.lit IntSum.add generalizing q with
  | case1 b rest s lo ih =>
    rw [Scan.read.eq_def, readBody.eq_def]
    simp only [lo, ↓reduceIte]
    by_cases z : q = 0
    · simp only [z, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro h
      have := (growth _ _ h).1
      simp only [leaves, IntSum.adds] at this
      omega
    · simp only [z, ↓reduceIte, charge, ih, leaves, IntSum.adds]
      apply and_congr_right; intro _
      omega
  | case2 b s lo hi tail top ih =>
    simp only [Scan.read, readBody, lo, top, ↓reduceIte]
    by_cases z : q = 0
    · simp only [z, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro h
      have := (growth _ _ h).1
      simp only [leaves, IntSum.adds] at this
      omega
    · simp only [z, ↓reduceIte, charge, ih, leaves, IntSum.adds]
      apply and_congr_right; intro _
      omega
  | case3 b s lo hi tail top => simp [Scan.read, readBody, lo, top]
  | case4 b s lo => simp [Scan.read, readBody, lo]
  | case5 rest r l s ih =>
    simp only [Scan.read, readBody, charge, ih, leaves, IntSum.adds]
    apply and_congr_right; intro _
    omega
  | case6 x => simp [Scan.read, readBody, leaves]; rintro rfl; omega
  | case7 b s h₁ h₂ h₃ =>
    rw [Scan.read.eq_def, readBody.eq_def]
    split <;> first | solve_by_elim | simp_all

theorem read_bound (b : Bytes) (s : List IntSum) (q : Nat) :
    (Scan.read b s q).2 ≤ 2 * q + s.length - 1 := by
  induction b, s, q using Scan.read.induct <;> rw [Scan.read.eq_def] <;>
    simp_all only [↓reduceIte, charge, List.length_cons, Nat.zero_le] <;> omega

/-- A second potential bounds the same charges using only input length.
It also covers quotas too large to constrain the read. -/
theorem read_bytes (b : Bytes) (s : List IntSum) (q : Nat) :
    3 * (Scan.read b s q).2 ≤ 2 * b.length + s.length - 1 := by
  induction b, s, q using Scan.read.induct <;> rw [Scan.read.eq_def] <;>
    simp_all only [↓reduceIte, charge, List.length_cons, Nat.mul_zero, Nat.zero_le] <;> omega

/-- Without the leaf cutoff a missing end permits an extra node. -/
theorem baseline_bound (b : Bytes) (cap : b.length ≤ 155) :
    (Scan.read (b.drop 31) [] 62).2 ≤ 82 := by
  have h := read_bytes (b.drop 31) [] 62
  rw [List.length_drop, List.length_nil] at h
  omega

theorem baseline_tight : ∃ b : Bytes, b.length = 155 ∧
    (Scan.read (b.drop 31) [] 62).2 = 82 ∧ (Scan.read (b.drop 31) [] 41).2 = 41 := by
  let ops : Bytes := (List.replicate 42 [65,127]).flatten ++ List.replicate 40 106
  refine ⟨(frame []).take 31 ++ ops, ?_, ?_, ?_⟩
  · rw [List.length_append]
    change 31 + ops.length = 155
    simp [ops]
  · change (Scan.read (List.replicate 40 106)
      (List.replicate 42 (.lit (sign7 127))) 20).2 + 42 = 82
    decide
  · change (Scan.read ops [] 41).2 = 41
    unfold ops
    decide

/-- Uniform leaf bound. The body-sensitive bound after lifting is sharper. -/
theorem fits_of_literals (t : IntSum) (ok : literals t) (cap : t.adds + 1 ≤ 41) :
    fits t = true ∧ (t.source.eval .nil : Int).natAbs ≤ 8192 * (t.adds + 1) := by
  induction t with
  | lit v =>
    simp only [literals, narrow] at ok
    simp only [fits, decide_eq_true_eq, IntSum.adds, IntSum.source, AxiomLang.Expr.eval]
    omega
  | add l r hl hr =>
    rw [IntSum.adds] at cap
    rw [literals] at ok
    obtain ⟨fl, bl⟩ := hl ok.1 (by omega)
    obtain ⟨fr, br⟩ := hr ok.2 (by omega)
    have := Int.natAbs_add_le (l.source.eval .nil) (r.source.eval .nil)
    simp only [fits, fl, fr, Bool.true_and, decide_eq_true_eq, IntSum.adds,
      IntSum.source, AxiomLang.Expr.eval]
    have range (x : Int) (hx : x.natAbs ≤ 8192 * (l.adds + r.adds + 1 + 1)) :
        -2147483648 ≤ x ∧ x < 2147483648 := by omega
    have bound := Nat.le_trans this (show _ ≤ 8192 * (l.adds + r.adds + 1 + 1) by omega)
    exact ⟨range _ bound, bound⟩

private theorem raw {b : Bytes} {t : IntSum} (h : Wasm.lift b = some t) :
    readBody IntSum.lit IntSum.add (b.drop 31) [] = some t := by
  simp [Wasm.lift, guard] at h
  split at h
  · rw [Option.bind_some] at h
    obtain ⟨u, hu, hg⟩ := Option.bind_eq_some_iff.mp h
    split at hg
    · cases hg
      exact hu
    · contradiction
  · contradiction

theorem parse_eq (b : Bytes) : (Scan.parse b).1 = Wasm.lift b := by
  apply Option.ext
  intro t
  unfold Scan.parse
  split
  · rename_i size
    simp only [Option.filter_eq_some_iff, decide_eq_true_eq, read_iff, leaves, Nat.zero_add]
    constructor
    · rintro ⟨⟨hr, cap⟩, hb⟩
      have ok := (fits_of_literals t ((growth _ _ hr).2 (by simp)) cap).1
      have len : (body t).length ≤ 123 := by
        rw [← hb, List.length_take, frame_length] at size
        omega
      apply lift_emit
      simp [emit, ok, len, hb]
    · intro h
      have hw : Wide.lift b = some t := by simp [Wide.lift, h]
      have hc := (Meter.lift_cost hw).1
      rw [lower_length] at hc
      have he := emit_lift h
      simp [emit] at he
      exact ⟨⟨raw h, by omega⟩, he.2⟩
  · rename_i big
    simp only [Wasm.lift, guard, big, ↓reduceIte]
    rfl

theorem lift_eq (b : Bytes) : (Scan.lift b).1 = Wide.lift b := by
  simp only [Scan.lift, Wide.lift]
  rw [← parse_eq]
  cases h : (Scan.parse b).1 <;> cases readWide b <;> simp [h]

private theorem wide_zero {b : Bytes} {v : Int} (h : readWide b = some v) :
    (Scan.parse b).2 = 0 := by
  unfold readWide at h
  split at h
  · dsimp only at h
    split at h
    · rename_i ok
      obtain ⟨hn, he⟩ := ok
      unfold encode at he
      rw [ite_eq_right hn] at he
      split at he
      · cases he
        have ge (x : Int) : ¬(cont x).toNat < 128 := by
          have hh : (cont x).toNat = (x % 128).toNat + 128 := Nat.mod_eq_of_lt (by omega)
          omega
        have drop (x : Int) : (triple x).drop 31 =
            [65, cont x, cont (x / 128), digit (x / 16384), 11] := rfl
        unfold Scan.parse
        split <;> simp [drop, Scan.read, ge]
      · contradiction
    · contradiction
  · contradiction

theorem lift_bound (b : Bytes) : (Scan.lift b).2 ≤ 81 := by
  have hp : (Scan.parse b).2 ≤ 81 := by
    unfold Scan.parse
    split
    · exact read_bound (b.drop 31) [] 41
    · exact Nat.zero_le _
  simp only [Scan.lift]
  split
  · exact hp
  · split
    · rename_i _ h
      simp [wide_zero h]
    · exact hp

theorem read_exact (b : Bytes) (s : List IntSum) (q : Nat) (t : IntSum)
    (h : (Scan.read b s q).1 = some t) :
    (Scan.read b s q).2 + 2 * leaves s + 1 = 2 * (t.adds + 1) + s.length := by
  induction b, s, q using Scan.read.induct <;> rw [Scan.read.eq_def] at h ⊢ <;>
    simp only [*, ↓reduceIte, charge, List.length_cons, leaves,
      Option.some.injEq, reduceCtorEq, List.length_nil] at h ⊢ <;> try contradiction
  all_goals first | (subst_vars; omega) |
    (rename_i ih; have eq := ih h; simp only [leaves, IntSum.adds, List.length_cons] at eq; omega)

theorem parse_exact {b : Bytes} {t : IntSum} (h : Wasm.lift b = some t) :
    (Scan.parse b).2 = 2 * t.adds + 1 := by
  rw [← parse_eq] at h
  unfold Scan.parse at h ⊢
  split
  · rename_i size
    simp only [size, ↓reduceIte, Option.filter_eq_some_iff] at h
    have hc := read_exact _ _ _ _ h.1
    simp only [leaves, List.length_nil] at hc
    dsimp only
    omega
  · rename_i big
    simp only [big, ↓reduceIte] at h
    contradiction

private def chain : Nat → IntSum
  | 0 => .lit 0
  | n + 1 => .add (chain n) (.lit 0)

private theorem witness : ∃ b t, Wasm.lift b = some t ∧ t.adds = 40 := by
  refine ⟨frame (body (chain 40)), chain 40, lift_emit ?_, by decide⟩
  have ok : fits (chain 40) = true := by decide
  have len : (body (chain 40)).length ≤ 123 := by decide
  simp [emit, ok, len]

theorem lift_tight : ∃ b, (Scan.lift b).1 ≠ none ∧ (Scan.lift b).2 = 81 := by
  obtain ⟨b, t, h, adds⟩ := witness
  have cost := parse_exact h
  rw [adds] at cost
  have hp := (parse_eq b).trans h
  refine ⟨b, ?_⟩
  simp [Scan.lift, hp, cost]

/-- The least uniform push quota preserving every old successful lift. -/
theorem quota_iff (q : Nat) :
    (∀ b t, Wasm.lift b = some t → (Scan.read (b.drop 31) [] q).1 = some t) ↔
      41 ≤ q := by
  constructor
  · intro all
    obtain ⟨b, t, h, adds⟩ := witness
    have le := ((read_iff _ _ _ _).mp (all b t h)).2
    rw [leaves] at le
    omega
  · intro cap b t h
    have hw : Wide.lift b = some t := by simp [Wide.lift, h]
    have hc := (Meter.lift_cost hw).1
    rw [lower_length] at hc
    exact (read_iff _ _ _ _).mpr ⟨raw h, by rw [leaves]; omega⟩

theorem recompile_eq (c : Contract) (fuel : Nat) (b : Bytes) :
    Scan.recompile c fuel b = Wide.recompile c fuel b := by
  unfold Scan.recompile Wide.recompile
  rw [lift_eq]
  simp only [Meter.loop_eq c fuel _ _ (AxiomVM.DStack.ofList_wf []) rfl]
  rfl

end AxiomProofs.Recompile.Wasm.Wide.Scan
