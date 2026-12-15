import AxiomLang.RecompileRV64
import Lean.Data.Json

open Lean Recompile
open Recompile.Wasm (Bytes)

namespace AlertStream

-- Recover the typed application through the existing VM encoding.
private def compileMask (cut : Int) : Option Mask := do
  let p ← Mask.ofCut cut
  let code ← AxiomVM.compile p.source
  Mask.fromBits (AxiomVM.encodeCode code)

private def block (bs : Bytes) (fuel : Nat) : Json :=
  let hex := String.join (bs.map fun b => b.toBitVec.toHex)
  Json.mkObj [("hex", toJson hex), ("fuel", toJson fuel)]

-- Internal interface. Only canonical integers from the bounded launcher.
def run (args : List String) (width : Option Nat := none) : Option Json := do
  let pin :: candidate :: stream := args | none
  guard (!stream.isEmpty && stream.length ≤ 64)
  let intent ← Mask.ofCut (← pin.toInt?)
  let proposed ← compileMask (← candidate.toInt?)
  -- ROLL has an independently fixed requirement, even on a rejected offer.
  if width.isSome then
    guard (intent.cut == 7 && stream.length ≥ 8)
  let matched := proposed == intent && width.getD 8 == 8
  let p ← if matched then some proposed else compileMask intent.cut
  guard (p == intent)
  let pair := RV64.emit p .pair
  let (out, fuel) ← RV64.recompile pair false 2
  guard (out == RV64.emit intent .single && fuel == 1)
  let mut original := #[]
  let mut compact := #[]
  for sample in stream do
    let x ← sample.toInt?
    guard (-2147483648 ≤ x ∧ x ≤ 2147483647)
    let (a, t, spare) ← RV64.exec pair 2 (RV64.word x) 100
    let (b, u, left) ← RV64.exec out fuel (RV64.word x) 100
    guard (a == RV64.word (intent.value x) && a == b &&
      t == RV64.word intent.cut && u == 100 && spare == 0 && left == 0)
    original := original.push a.toNat
    compact := compact.push b.toNat
  let fields := [("matched", toJson matched), ("original", block pair 2),
    ("compact", block out fuel), ("pair_bits", toJson original),
    ("compact_bits", toJson compact)]
  if width.isSome then
    -- Compute every full window directly, independent of reuse and dispatch.
    let counts := (List.range (stream.length - 7)).map fun i =>
      (original.extract i (i + 8)).toList.sum
    return Json.mkObj (("counts", toJson counts) :: fields)
  return Json.mkObj fields

end AlertStream

def main (args : List String) : IO UInt32 := do
  let result := match args with
    | "roll" :: width :: rest => width.toNat?.bind fun w => AlertStream.run rest (some w)
    | _ => AlertStream.run args
  let some report := result | return 2
  IO.println report.compress
  return 0
