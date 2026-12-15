import Init

/- Arithmetic obligations for base-10^19 input on a 64-bit limb backend.
   These do not identify C strings with Lean String.toNat?. -/
namespace DecimalBlock

theorem digit (acc d : Nat) (hp : acc < 10^18) (hd : d < 10) :
    acc * 10 + d < 10^19 ∧ acc * 10 + d < 2^64 := by
  omega

theorem carry (word incoming : Nat) (hw : word < 2^64) (hi : incoming < 10^19) :
    let t := word * 10^19 + incoming
    t < 2^128 ∧ t / 2^64 < 10^19 ∧
    t % 2^64 + 2^64 * (t / 2^64) = t := by
  dsimp
  omega

private def value : List Nat → Nat
  | [] => 0
  | w :: ws => w + 2^64 * value ws

private def update : List Nat → Nat → List Nat
  | [], c => if c = 0 then [] else [c]
  | w :: ws, c =>
    let t := w * 10^19 + c
    t % 2^64 :: update ws (t / 2^64)

theorem blockValue (ws : List Nat) (c : Nat) :
    value (update ws c) = value ws * 10^19 + c := by
  induction ws generalizing c with
  | nil =>
    by_cases h : c = 0 <;> simp [update, value, h]
  | cons w ws ih =>
    simp only [update, value, ih, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega

theorem capacity (digits : Nat) (h : 0 < digits) :
    let blocks := 1 + (digits - 1) / 19
    (blocks - 1) * 19 < digits ∧ digits ≤ blocks * 19 := by
  dsimp
  omega

theorem blocksFit (k : Nat) : (10^19 : Nat)^k ≤ (2^64)^k := by
  exact Nat.pow_le_pow_left (by decide) k

example : (10^19 : Nat) < 2^64 ∧ 2^64 < (10^20 : Nat) := by decide
example : (18446744073709551616 : Nat) % 2^64 = 0 := by decide
example : (340282366920938463463374607431768211456 : Nat) / 2^64 = 2^64 := by decide

end DecimalBlock
