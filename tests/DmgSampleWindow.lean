import Std

namespace DmgSampleWindow

-- T cycles relative to VBlank. The successful LY read is at phase p.
-- A write occupies [oam, oam + 4) in the assumed bus model.
theorem commitWindow (p step : Nat) (hp : p < 32)
    (hs : 156 ≤ step ∧ step ≤ 184) :
    let sample := p + 72
    let poll := sample + 140 + step + 64
    let ram := poll - 48
    let oam := poll - 24
    sample < ram ∧ ram + 4 ≤ oam ∧ oam + 4 + 4089 ≤ 4560 ∧
      poll + 28 ≥ 456 := by
  dsimp
  omega

-- An event at the sampling instant is included in the new state.
def newKey (event sample : Nat) : Bool := decide (event ≤ sample)

theorem reversal (event first : Nat) :
    newKey event first ≠ newKey event (first + 24) ↔
      first < event ∧ event ≤ first + 24 := by
  unfold newKey
  by_cases h : event ≤ first <;> by_cases k : event ≤ first + 24 <;>
    simp [h, k] <;> omega

example : newKey 80 72 = false ∧ newKey 80 80 = true := by decide
example : newKey 81 80 = false := by decide
example : ¬ (4560 + 4 ≤ (4560 : Nat)) := by decide

#print axioms commitWindow
#print axioms reversal
end DmgSampleWindow
