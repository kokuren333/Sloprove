import Std

namespace DmgScaledMove

-- On validated button words the emitted loads (or SLA for step 2)
-- produce either zero or the configured displacement.
def scaled (k b : Int) := if b = 0 then 0 else k

theorem sla (b : Int) (h : b = 0 ∨ b = 1) :
    (b + b) % 256 = scaled 2 b := by
  rcases h with h | h <;> simp [h, scaled]

theorem intermediate (x l r k hi : Int)
    (hx : 0 ≤ x ∧ x ≤ hi) (hk : 1 ≤ k ∧ hi + k ≤ 32767)
    (hl : l = 0 ∨ l = 1) (hr : r = 0 ∨ r = 1) :
    let a := x + scaled k r
    let y := a - scaled k l
    (Int16.ofInt x + Int16.ofInt (scaled k r)).toInt = a ∧
    (Int16.ofInt a - Int16.ofInt (scaled k l)).toInt = y ∧
    y = x + k * (r - l) := by
  dsimp only
  rw [← Int16.ofInt_add, ← Int16.ofInt_sub]
  refine ⟨Int16.toInt_ofInt_of_le ?_ ?_, Int16.toInt_ofInt_of_le ?_ ?_, ?_⟩
  all_goals rcases hl with h | h <;> rcases hr with g | g <;> simp [h, g, scaled] <;> omega

-- A low-byte borrow feeds SBC. Nonzero high bytes after a
-- non-borrowing subtraction imply saturation at the upper bound.
theorem clamp (a b lo hi : Int) (ha : 0 ≤ a ∧ a ≤ 32767)
    (hb : 0 ≤ b ∧ b ≤ 32767) (h : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 152) :
    let borrow : Int := if a % 256 < b % 256 then 1 else 0
    let high := a / 256 - b / 256 - borrow
    let low := (a % 256 - b % 256) % 256
    high * 256 + low = a - b ∧
    (if high < 0 then lo else if high ≠ 0 then hi
     else if low < lo then lo else if hi < low then hi else low) =
      max lo (min hi (a - b)) := by
  dsimp only
  split <;> repeat' first | omega | split

#print axioms sla
#print axioms intermediate
#print axioms clamp
end DmgScaledMove
