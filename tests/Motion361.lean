import Std

namespace Motion361

def oracle (x l r : Int) : Int :=
  if l = r then x
  else if l = 1 then (if x = 0 then 0 else x - 1)
  else if x = 152 then 152 else x + 1

def clip (y : Int) : Int := if y < 0 then 0 else if y > 152 then 152 else y

def checked (x l r : Int) : Int :=
  if x < 0 ∨ x > 152 ∨ l < 0 ∨ l > 1 ∨ r < 0 ∨ r > 1 then -1
  else clip (x + r - l)

theorem rejects (x l r : Int)
    (bad : ¬ (0 ≤ x ∧ x ≤ 152 ∧ 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1)) :
    checked x l r = -1 := by
  unfold checked
  split <;> omega

theorem agrees (x l r : Int)
    (valid : 0 ≤ x ∧ x ≤ 152 ∧ 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1) :
    let y := x + r - l;
    -1 ≤ y ∧ y ≤ 153 ∧ 0 ≤ x + r ∧ x + r ≤ 153 ∧
    checked x l r = oracle x l r ∧
    y + (if y < 0 then 1 else 0) - (if y > 152 then 1 else 0) = oracle x l r ∧
    x + (if r > l ∧ x < 152 then 1 else 0) -
      (if l > r ∧ x > 0 then 1 else 0) = oracle x l r ∧
    0 ≤ oracle x l r ∧ oracle x l r ≤ 152 := by
  dsimp only
  unfold checked clip oracle
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  all_goals repeat' first | omega | split

theorem packedGuard (x l r : BitVec 32) :
    (x ≤ 152 ∧ (l ||| r) ≤ 1) ↔
    (BitVec.sle 0 x ∧ x.sle 152 ∧ BitVec.sle 0 l ∧ l.sle 1 ∧ BitVec.sle 0 r ∧ r.sle 1) := by
  simp only [BitVec.sle_iff_toInt_le, BitVec.le_def, BitVec.toNat_or]
  simp [BitVec.toInt_eq_toNat_cond]
  have hl := Nat.left_le_or (n := l.toNat) (m := r.toNat)
  have hr := Nat.right_le_or (n := l.toNat) (m := r.toNat)
  constructor
  · intro h; omega
  · intro h
    constructor
    · omega
    · have a : l.toNat = 0 ∨ l.toNat = 1 := by omega
      have b : r.toNat = 0 ∨ r.toNat = 1 := by omega
      rcases a with a | a <;> rcases b with b | b <;> rw [a, b] <;> decide

#print axioms packedGuard
#print axioms rejects
#print axioms agrees
end Motion361
