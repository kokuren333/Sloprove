import AxiomLang.RecompileRV64

namespace Alerts

/-- Fixed intent, independent of block selection, training and the host parser. -/
def count (xs : List Recompile.RV64.Reg) : Nat :=
  (xs.filter fun x => decide (x.toInt < 7)).length

/-- Diagnostic bit i means exact equality to the preceding input.
Position zero compares to the previous batch's last key, if retained. -/
def hitMask (prev : Option Recompile.RV64.Reg) : List Recompile.RV64.Reg → Nat
  | [] => 0
  | x :: xs => (if prev = some x then 1 else 0) + 2 * hitMask (some x) xs

end Alerts

/-- Width and signed cutoff are independent of the proposed schedule. -/
def Alerts.frame (xs : List Recompile.RV64.Reg) (p : Nat) :=
  (xs.drop p).take 8
