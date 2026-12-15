import AxiomLang.RecompileWasmSelect
import AxiomVM.DepthCounted

/-! # Metered replay of lifted Wasm sums at fresh entry

The charge is one magnitude test per successful VM step, including
a result that violates the cap. Parsing and VM fuel are separate.
-/

open AxiomVM

namespace Recompile.Wasm.Wide.Meter

def topOK (limit : Nat) : List Value → Bool
  | .int v :: _ => decide (v.natAbs ≤ limit)
  | _ => false

/-- Internal loop. The caller must establish well-formed depth and range
of the entire incoming stack. Only the empty stack is used at entry. -/
def loop (c : Contract) : Nat → List Instr → DStack → Option (Int × Nat) × Nat
  | fuel, [], s =>
    match s.vals with
    | [.int v] => (some (v, fuel), 0)
    | _ => (none, 0)
  | fuel + 1, i :: rest, s =>
    if sumOp i then
      match stepD c.maxStack [] i s with
      | .error _ => (none, 0)
      | .ok next =>
        if topOK c.maxAbs next.vals then
          let (result, cost) := loop c fuel rest next
          (result, cost + 1)
        else (none, 1)
    else (none, 0)
  | _, _, _ => (none, 0)

def inspect (c : Contract) (p : Request) : Option (Int × Nat) × Nat :=
  match Wide.lift p.1 with
  | none => (none, 0)
  | some t => loop c p.2 t.lower (DStack.ofList [])

/-- Same policy and short circuit order as Wide.select. Include work
spent on a refused reference or proposal. -/
def choose (c : Contract) (ref candidate : Request) : Request × Nat :=
  if c.allowReplacement && !c.observeSteps && (candidate.1.take 37).length ≤ 36 then
    let (result, spent) := inspect c ref
    match result with
    | none => (ref, spent)
    | some r =>
      let (proposal, extra) := inspect c candidate
      let ok := proposal == some r && candidate.1.length < ref.1.length
      (if ok then candidate else ref, spent + extra)
  else (ref, 0)

end Recompile.Wasm.Wide.Meter
