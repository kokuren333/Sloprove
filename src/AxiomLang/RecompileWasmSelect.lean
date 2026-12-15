import AxiomLang.RecompileWasmWide

/-! # Hosted selection of supplied Wasm modules at entry

The candidate producer is outside the decision procedure. Both artifacts
must lift and replay under the same contract, including intermediate peaks.
-/

namespace Recompile.Wasm.Wide

abbrev Request := Bytes × Nat

/-- Return the signed value and unused VM fuel. Refusal is observable. -/
def monitor (c : Contract) (p : Request) : Option (Int × Nat) := do
  let t ← lift p.1
  replay c p.2 t.lower []

/-- The minimum is always at most 36 bytes. Check that cap before parsing
the proposal. Compare lengths only after successful bounded reads. -/
def accepts (c : Contract) (ref candidate : Request) : Bool :=
  if c.allowReplacement && !c.observeSteps && (candidate.1.take 37).length ≤ 36 then
    match monitor c ref with
    | none => false
    | some result =>
      monitor c candidate == some result && candidate.1.length < ref.1.length
  else false

/-- Keeping the original request does not override a monitor refusal. -/
def select (c : Contract) (ref candidate : Request) : Request :=
  if accepts c ref candidate then candidate else ref

end Recompile.Wasm.Wide
