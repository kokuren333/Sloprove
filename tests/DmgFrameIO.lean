import Std

namespace DmgFrameIO

-- Low two P1 bits, directions selected. Ignore unrelated upper bits.
def decode (p : Nat) : Nat × Nat :=
  let inverted := 255 - p
  ((inverted / 2) % 2, inverted % 2)

theorem buttons (u l r : Nat) (hu : u < 64) (hl : l ≤ 1) (hr : r ≤ 1) :
    decode (4*u + 2*(1-l) + (1-r)) = (l,r) := by
  unfold decode
  apply Prod.ext <;> simp only <;> omega

def update (x k hi l r : Int) := max 0 (min hi (x + k * (r-l)))

theorem sprite (x k hi l r : Int) (h : 0 ≤ hi ∧ hi ≤ 152) :
    let y := update x k hi l r
    8 ≤ (y+8) % 256 ∧ (y+8) % 256 ≤ 160 ∧ (y+8) % 256 - 8 = y := by
  unfold update
  omega

theorem cancel (x k hi b : Int) (h : 0 ≤ x ∧ x ≤ hi) :
    update x k hi b b = x := by
  simp only [update, Int.sub_self, Int.mul_zero, Int.add_zero]
  omega

example : decode 238 = (0,1) := by decide
example : decode 237 = (1,0) := by decide
example : update 1 2 100 1 0 = 0 := by decide
example : update 151 1 152 0 1 = 152 := by decide

#print axioms buttons
#print axioms sprite
#print axioms cancel
end DmgFrameIO
