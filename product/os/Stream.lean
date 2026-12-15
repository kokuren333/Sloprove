import AxiomLang.RecompileRV64
import Lean.Data.Json

open Lean Recompile
open Recompile.Wasm (Bytes)

namespace AlertStream

-- The only variable is the signed input. The application owns both mask arms.
private def compileMask (cut : Int) : Option (Mask × List Bool) := do
  let p ← Mask.ofCut cut
  let raw : AxiomLang.Raw := .lt (.var 0) (.litInt cut)
  let test ← AxiomLang.expect .bool (AxiomLang.infer [.int] raw)
  let expr : AxiomLang.Expr [.int] .int := .ite test (.litInt 1) (.litInt 0)
  guard (test.erase == raw && expr.erase == p.source.erase)
  guard (AxiomVM.budget expr == some (6, 3))
  let code ← AxiomVM.compile expr
  let bits := AxiomVM.encodeCode code
  let recovered ← Mask.fromBits bits
  guard (recovered == p && bits == p.bits)
  return (recovered, bits)

private def block (bs : Bytes) (fuel : Nat) : Json :=
  let hex := String.join (bs.map fun b => b.toBitVec.toHex)
  Json.mkObj [("hex", toJson hex), ("fuel", toJson fuel)]

-- Internal interface. Only canonical integers from the bounded launcher.
def run (args : List String) (width : Option Nat := none)
    (generation : Option String := none) : Option Json := do
  let pin :: candidate :: stream := args | none
  guard (!stream.isEmpty && stream.length ≤ 64)
  let intent ← Mask.ofCut (← pin.toInt?)
  let (proposed, compiled) ← compileMask (← candidate.toInt?)
  -- ROLL has an independently fixed requirement, even on a rejected offer.
  if width.isSome then
    guard (intent.cut == 7 && stream.length ≥ 8)
  let matched := proposed == intent && width.getD 8 == 8
  let (p, bits) ← if matched then some (proposed, compiled) else compileMask intent.cut
  guard (p == intent)
  let pair := RV64.emit p .pair
  let (out, fuel) ← RV64.recompile pair false 2
  guard (out == RV64.emit intent .single && fuel == 1)
  let mut original := #[]
  let mut compact := #[]
  for sample in stream do
    let x ← sample.toInt?
    guard (-2147483648 ≤ x ∧ x ≤ 2147483647)
    if generation.isSome then
      let .inl (.ok (.int y)) ← AxiomVM.runEncoded 3 6 [.int x] bits | none
      guard (y == intent.value x)
    let (a, t, spare) ← RV64.exec pair 2 (RV64.word x) 100
    let (b, u, left) ← RV64.exec out fuel (RV64.word x) 100
    guard (a == RV64.word (intent.value x) && a == b &&
      t == RV64.word intent.cut && u == 100 && spare == 0 && left == 0)
    original := original.push a.toNat
    compact := compact.push b.toNat
  let fields := [("matched", toJson matched), ("original", block pair 2),
    ("compact", block out fuel), ("pair_bits", toJson original),
    ("compact_bits", toJson compact)]
  let fields := if let some gen := generation then
    -- Re-encode the recovered candidate, even when only the pin may run.
    let source := s!"p1:{gen}:x<{proposed.cut}"
    ("source", toJson source) :: ("vm_bits", toJson bits.length) :: fields
  else fields
  if width.isSome then
    -- Compute every full window directly, independent of reuse and dispatch.
    let counts := (List.range (stream.length - 7)).map fun i =>
      (original.extract i (i + 8)).toList.sum
    return Json.mkObj (("counts", toJson counts) :: fields)
  return Json.mkObj fields

end AlertStream

def main (args : List String) : IO UInt32 := do
  let result := match args with
    | "predicate" :: gen :: rest => AlertStream.run rest none (some gen)
    | "predicate-roll" :: gen :: rest => AlertStream.run rest (some 8) (some gen)
    | "roll" :: width :: rest => width.toNat?.bind fun w => AlertStream.run rest (some w)
    | _ => AlertStream.run args
  let some report := result | return 2
  IO.println report.compress
  return 0
