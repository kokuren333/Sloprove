import AxiomLang.RecompileRV64

namespace Alerts

/-- Fixed intent, independent of block selection, training and the host parser. -/
def count (xs : List Recompile.RV64.Reg) : Nat :=
  (xs.filter fun x => decide (x.toInt < 7)).length

end Alerts
