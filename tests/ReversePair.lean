import AxiomVM.VM

namespace ReversePair
open AxiomVM

/-- Swap two adjacent bits. The arithmetic identity is valid only for x < 4.
    The input is an environment slot, never a constant in the program. -/
private def code : List Instr :=
  [.load 0, .pushInt 2, .mul, .load 0, .pushInt 2, .lt,
   .pushInt 0, .pushInt 3, .select, .sub]

private def checked (x : Int) : Option Outcome :=
  if 0 ≤ x ∧ x < 4 then some (exec 4 [.int x] 10 code []) else none

theorem swap_correct : ∀ x : Fin 4,
    checked x.val = some (.cont [.int (↑(2 * (x.val % 2) + x.val / 2) : Int)] 0) := by
  decide

theorem outside (x : Int) (h : x < 0 ∨ 4 ≤ x) : checked x = none := by
  unfold checked
  exact ite_eq_right (by omega)

example : exec 4 [.int 1] 9 code [] = .outOfFuel := by decide
example : exec 3 [.int 1] 10 code [] = .trap .stackOverflow := by decide
example : exec 4 [.nat 1] 10 code [] = .trap .typeMismatch := by decide
example : exec 4 [] 10 code [] = .trap .unboundVar := by decide

#print axioms swap_correct
#print axioms outside
end ReversePair
