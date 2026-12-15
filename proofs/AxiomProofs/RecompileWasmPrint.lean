import AxiomLang.RecompileWasmPrint
import AxiomProofs.RecompileWasmScan

/-! # Exact payload cost and preservation of Scan on every input -/

open Recompile Recompile.Wasm Recompile.Wasm.Wide Recompile.Wasm.Wide.Print

namespace AxiomProofs.Recompile.Wasm.Wide.Print

/-- Abstract persistent list append copies its left spine once. -/
def cat (p q : Output) : Output :=
  (p.1 ++ q.1, p.2 + q.2 + p.1.length)

/-- Construction from individual bytes, without free prebuilt lists. -/
inductive Built : Output → Prop where
  | empty : Built ([], 0)
  | cons (b : UInt8) {p} : Built p → Built (put b p)
  | append {p q} : Built p → Built q → Built (cat p q)

theorem lower {p : Output} (h : Built p) : p.1.length ≤ p.2 := by
  induction h with
  | empty => exact Nat.le_refl _
  | cons b _ ih => exact Nat.succ_le_succ ih
  | append _ _ hl hr =>
    simp only [cat, List.length_append]
    omega

private theorem literal_built (x : Int) {p : Output} (hp : Built p) :
    Built (putLit x p) := by
  unfold putLit
  split <;> repeat first | apply Built.cons | exact hp

private theorem write_built (t : IntSum) {p : Output} (hp : Built p) :
    Built (write t p) := by
  induction t generalizing p with
  | lit x => exact literal_built x hp
  | add l r hl hr => exact hl (hr (.cons _ hp))

theorem write_eq (t : IntSum) (p : Output) :
    write t p = (body t ++ p.1, (body t).length + p.2) := by
  induction t generalizing p with
  | lit x =>
    simp only [write, putLit, body, constant, cont]
    split <;> simp [put] <;> omega
  | add l r hl hr =>
    simp only [write, hl, hr, put, body, List.append_assoc, List.length_append,
      List.length_cons, List.length_nil, List.cons_append, List.nil_append, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩

theorem payload_eq (t : IntSum) :
    payload t = (body t ++ [11], (body t).length + 1) := by
  rw [payload, write_eq]
  rfl

theorem minimum (t : IntSum) :
    Built (payload t) ∧ (payload t).1 = body t ++ [11] ∧
    ∀ p, Built p → p.1 = body t ++ [11] → (payload t).2 ≤ p.2 := by
  refine ⟨write_built t (.cons _ .empty), ?_, ?_⟩
  · rw [payload_eq]
  intro p hp he
  have := lower hp
  rw [he, List.length_append] at this
  rw [payload_eq]
  exact this

/-- Instrument the two left-associated appends in body and the final
append of the end byte in frame. The prefix is outside both meters. -/
def baseline : IntSum → Output
  | .lit x => putLit x ([], 0)
  | .add l r => cat (cat (baseline l) (baseline r)) (put 106 ([], 0))

def original (t : IntSum) := cat (baseline t) (put 11 ([], 0))

private theorem baseline_spec (t : IntSum) :
    Built (baseline t) ∧ (baseline t).1 = body t ∧
    (body t).length + 6 * t.adds ≤ (baseline t).2 ∧ 2 ≤ (body t).length := by
  induction t with
  | lit x =>
    refine ⟨literal_built x .empty, ?_⟩
    simp only [baseline, putLit, body, constant, cont, IntSum.adds]
    split <;> simp [put]
  | add l r hl hr =>
    refine ⟨.append (.append hl.1 hr.1) (.cons _ .empty), ?_⟩
    simp only [baseline, cat, put, hl.2.1, hr.2.1, body, IntSum.adds, List.length_append,
      List.length_cons, List.length_nil]
    refine ⟨trivial, ?_⟩
    omega

theorem savings (t : IntSum) :
    Built (original t) ∧ (original t).1 = (payload t).1 ∧
      (payload t).2 + (body t).length + 6 * t.adds ≤ (original t).2 := by
  obtain ⟨ok, he, le, _⟩ := baseline_spec t
  refine ⟨.append ok (.cons _ .empty), ?_⟩
  simp only [original, cat, put, he, payload_eq]
  refine ⟨trivial, ?_⟩
  omega

theorem pack_eq (t : IntSum) :
    pack t = (frame (body t), (body t).length + 1) := by
  rw [pack, payload_eq]
  rfl

theorem parse_eq (b : Bytes) : (Print.parse b).1 = Scan.parse b := by
  unfold Print.parse Scan.parse
  split
  · dsimp only
    cases h : Scan.read (b.drop 31) [] 41 with
    | mk val cost =>
      cases val with
      | none => rfl
      | some t =>
        by_cases e : frame (body t) = b <;> simp [pack_eq, e, Option.filter]
  · rfl

theorem lift_eq (b : Bytes) : Print.lift b = Scan.lift b := by
  unfold Print.lift Scan.lift
  rw [parse_eq]
  rfl

theorem recompile_eq (c : Contract) (fuel : Nat) (b : Bytes) :
    Print.recompile c fuel b = Wide.recompile c fuel b := by
  rw [← Scan.recompile_eq]
  unfold Print.recompile Scan.recompile
  rw [lift_eq]

private def weight : List IntSum → Nat
  | [] => 0
  | t :: s => (body t).length + weight s

/-- A padded immediate can shrink, never expand. No canonicality hypothesis
is available yet when the comparison payload has to be constructed. -/
private theorem read_size (b : Bytes) (s : List IntSum) {t : IntSum}
    (h : readBody IntSum.lit IntSum.add b s = some t) :
    (body t).length + 1 ≤ b.length + weight s := by
  induction b, s using readBody.induct IntSum.lit IntSum.add with
  | case1 b rest s lo ih =>
    rw [readBody.eq_def] at h
    simp only [lo, ↓reduceIte] at h
    have le := ih h
    have d : small (sign7 b) = true := by
      unfold small
      apply decide_eq_true
      unfold sign7
      split <;> omega
    simp only [weight, body, constant, d, ↓reduceIte, List.length_cons, List.length_nil] at le ⊢
    omega
  | case2 b s lo hi tail top ih =>
    simp only [readBody, lo, top, ↓reduceIte] at h
    have le := ih h
    simp only [weight, body, constant, List.length_cons] at le ⊢
    split at le <;> simp only [List.length_cons, List.length_nil] at le <;> omega
  | case3 b s lo hi tail top => simp [readBody, lo, top] at h
  | case4 b s lo => simp [readBody, lo] at h
  | case5 rest r l s ih =>
    rw [readBody] at h
    have le := ih h
    simp only [weight, body, List.length_append, List.length_cons, List.length_nil] at le ⊢
    omega
  | case6 x =>
    rw [readBody] at h
    cases h
    simp [weight, Nat.add_comm]
  | case7 b s h₁ h₂ h₃ =>
    rw [readBody.eq_def] at h
    split at h <;> first | contradiction | solve_by_elim

theorem parse_bound (b : Bytes) :
    (Print.parse b).2 ≤ min 124 (b.length - 31) := by
  unfold Print.parse
  split
  · rename_i size
    dsimp only
    cases h : (Scan.read (b.drop 31) [] 41).1 with
    | none => exact Nat.zero_le _
    | some t =>
      have le := read_size _ _ ((Scan.read_iff _ _ _ _).mp h).1
      rw [List.length_drop, weight] at le
      rw [List.length_take] at size
      simp only [pack_eq]
      omega
  · exact Nat.zero_le _

theorem parse_exact {b : Bytes} {t : IntSum} (h : Wasm.lift b = some t) :
    (Print.parse b).2 + 31 = b.length := by
  have he := emit_lift h
  simp [emit] at he
  have hp := (Scan.parse_eq b).trans h
  unfold Print.parse Scan.parse at *
  split
  · rename_i size
    simp only [size, ↓reduceIte, Option.filter_eq_some_iff] at hp
    simp only [hp.1, pack_eq]
    have len := congrArg List.length he.2
    rw [frame_length] at len
    omega
  · rename_i big
    simp only [big, ↓reduceIte] at hp
    contradiction

private def chain : Nat → IntSum
  | 0 => .lit 64
  | n + 1 => .add (chain n) (.lit 0)

private theorem chain_len (n : Nat) : (body (chain n)).length = 3 * n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain, body, List.length_append, List.length_append, ih]
    change 3 * n + 3 + 2 + 1 = _
    omega

theorem ceiling_iff (k : Nat) :
    (∀ b, (Print.parse b).2 ≤ k) ↔ 124 ≤ k := by
  constructor
  · intro all
    let t := chain 40
    have ok : fits t = true := by unfold t; decide
    have len : (body t).length = 123 := chain_len 40
    have h : emit t = some (frame (body t)) := by simp [emit, ok, len]
    have cost := parse_exact (lift_emit h)
    rw [frame_length, len] at cost
    have := all (frame (body t))
    omega
  · exact fun bound b => Nat.le_trans (parse_bound b) (Nat.le_trans (Nat.min_le_left _ _) bound)

end AxiomProofs.Recompile.Wasm.Wide.Print
