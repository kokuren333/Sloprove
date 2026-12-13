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

namespace ThreeLimbCapacity

/-- Each partial product precedes its row carry, which fits in six limbs. -/
theorem threeLimbIndex (i j n : Nat) (hi : i < 3) (hj : j < n) (hn : n ≤ 3) :
    i+j < i+n ∧ i+n < 6 := by omega

end ThreeLimbCapacity

namespace ThreeLimbCapacity

/-- Reconstruction of a row from its three product digits and final carry. -/
theorem threeLimbRow (b x y₀ y₁ y₂ p₀ p₁ p₂ r₀ r₁ r₂ c₁ c₂ c₃ : Nat)
    (h₀ : x*y₀+p₀ = r₀+b*c₁)
    (h₁ : x*y₁+p₁+c₁ = r₁+b*c₂)
    (h₂ : x*y₂+p₂+c₂ = r₂+b*c₃) :
    x*(y₀+b*(y₁+b*y₂)) + (p₀+b*(p₁+b*p₂)) =
      r₀+b*(r₁+b*(r₂+b*c₃)) := by
  grind

/-- Append a half-limb to an already divided high prefix. -/
theorem decimalPrefix (p q r w : Nat) (hp : p = q*1000000000 + r)
    (hr : r < 1000000000) (hw : w < 2^32) :
    let t := r*2^32+w
    t < 2^62 ∧ t/1000000000 < 2^32 ∧
      p*2^32+w = (q*2^32+t/1000000000)*1000000000+t%1000000000 := by
  dsimp
  omega

end ThreeLimbCapacity
