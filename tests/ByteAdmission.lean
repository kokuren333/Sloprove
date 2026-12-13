import AxiomVM.SessionEntry

namespace ByteAdmission
open AxiomLang AxiomVM AxiomVM.Kernel

-- Independent fresh calls. Composition is outside the VM.
def readDigit (n : Int) (fuel : Nat := 1) : Option Int := do
  let (s, used) ← sessionRunRaw 1 1 fuel (.litInt n)
  match s.ready, s.trapped, s.finished, used with
  | [], [], [(1, [.int v])], 1 => if 0 ≤ v ∧ v < 16 then some v else none
  | _, _, _, _ => none

theorem digit (n : Int) (lo : 0 ≤ n) (hi : n < 16) :
    readDigit n 1 = some n := by
  have w : n.natAbs + 1 ≤ 20 := by omega
  unfold readDigit sessionRunRaw sessionBootRaw sessionBootRawAt
  simp only [checkClosedWeighted, Raw.weight, sessionCap, w, ite_true]
  change (if 0 ≤ n ∧ n < 16 then some n else none) = some n
  exact ite_eq_left ⟨lo, hi⟩

def joinDigits (h l : Int) : Option Int := do
  let a ← readDigit h
  let b ← readDigit l
  return 16*a + b

theorem roundTrip (x : Int) (lo : 0 ≤ x) (hi : x < 256) :
    joinDigits (x / 16) (x % 16) = some x := by
  unfold joinDigits
  rw [digit _ (by omega) (by omega), digit _ (by omega) (by omega)]
  change some (16 * (x / 16) + x % 16) = some x
  congr 1
  omega

example : (sessionRunRaw 1 1 1 (.litInt 19)).isSome = true := by decide
example : (sessionRunRaw 1 1 1 (.litInt 20)).isSome = false := by decide
example : (sessionRunRaw 1 1 1 (.litInt (-20))).isSome = false := by decide
example : (sessionRunRaw 1 1 1 (.var 0)).isSome = false := by decide
example : (sessionRunRaw 1 1 1 (.litBool true)).isSome = false := by decide
example : (sessionRunRaw 1 1 0 (.litInt 15)).isSome = true := by decide
example : readDigit 15 0 = none := by decide
example : joinDigits 16 0 = none := by decide
example : joinDigits 0 (-1) = none := by decide
example : joinDigits 0 19 = none := by decide
example : joinDigits 15 15 = some 255 := by decide
#print axioms digit
#print axioms roundTrip
end ByteAdmission
