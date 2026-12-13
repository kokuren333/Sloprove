import Init

namespace ThreeLimbCapacity

/-- Decimal digits of the magnitude only, excluding sign and terminator. -/
theorem product (x y : Nat) (hx : x < 2^192) (hy : y < 2^192) :
    x*y < 2^384 ∧ x*y < 10^116 := by
  have h := Nat.mul_le_mul (show x ≤ 2^192 - 1 by omega)
    (show y ≤ 2^192 - 1 by omega)
  omega

example : 10^115 ≤ (2^192 - 1 : Nat) * (2^192 - 1) := by decide

end ThreeLimbCapacity
