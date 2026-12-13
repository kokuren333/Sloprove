import Std

namespace DmgMotion

def guardWords (x l r : Nat) : Prop :=
  x / 256 + l / 256 + r / 256 = 0 ∧ x % 256 < 153 ∧ l % 256 < 2 ∧ r % 256 < 2

theorem accepted (x l r : Nat) :
    guardWords x l r ↔ x ≤ 152 ∧ l ≤ 1 ∧ r ≤ 1 := by
  unfold guardWords
  omega

theorem fused (a b c : UInt8) :
    (a ||| b ||| c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  simp [UInt8.or_eq_zero_iff, and_assoc]

def branch (x l r : Int) : Int :=
  if l = r then x else if l = 1 then (if x = 0 then 0 else x - 1)
  else (if x = 152 then 152 else x + 1)

theorem signedStep (x l r : Int) (hx : 0 ≤ x ∧ x ≤ 152)
    (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    let y := x + r - l;
    -1 ≤ y ∧ y ≤ 153 ∧
    (if y < 0 then 0 else min 152 (y % 65536)) = branch x l r ∧
    0 ≤ branch x l r ∧ branch x l r ≤ 152 := by
  dsimp [branch]
  by_cases he : l = r <;> by_cases hm : l = 1 <;> simp [he, hm] <;>
    repeat' first | omega | split

-- After the guard, the high bytes of all operands vanish.
-- SUB on the low byte produces the borrow consumed by SBC on the high byte.
theorem bytePair (x l r : Int) (hx : 0 ≤ x ∧ x ≤ 152)
    (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    let y := x + r - l;
    let borrow : Int := if x + r < l then 1 else 0;
    let high := (-borrow) % 256;
    let low := y % 256;
    x + r < 256 ∧ high * 256 + low = y % 65536 ∧
    (if borrow = 1 then 0 else if low ≥ 153 then 152 else low) = branch x l r := by
  have h := signedStep x l r hx hl hr
  dsimp only at h ⊢
  by_cases hb : x + r < l <;> simp [hb] <;> repeat' first | omega | split

#print axioms bytePair
#print axioms accepted
#print axioms fused
#print axioms signedStep
end DmgMotion
