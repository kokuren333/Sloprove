import AxiomLang.RecompileRV64
import Lean.Data.Json

open Lean Recompile
open Recompile.Wasm (Bytes)

namespace ThresholdPlan

private def source := RV64.emit ⟨7, rfl⟩ .pair

private def hex (bs : Bytes) : String :=
  String.join (bs.map fun b => b.toBitVec.toHex)

private def lowerHex (s : String) : Bool :=
  s.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

-- The canonical task string doubles as the complete proposal key.
private def parseTask (s : String) : Except String (Bool × Nat) := do
  if s.utf8ByteSize > 36 then throw "task_too_large"
  let ["rv1", generation, code, scratch, budget] := s.splitOn ":"
    | throw "malformed_task"
  unless generation.length == 8 && lowerHex generation && code.length == 16 &&
      lowerHex code && budget.length == 1 do throw "malformed_task"
  let some fuel := budget.toNat? | throw "malformed_task"
  let live ← match scratch with
    | "dead" => pure false
    | "live" => pure true
    | _ => throw "malformed_task"
  unless code == hex source do throw "unsupported_source"
  if fuel > 2 then throw "over_budget"
  return (live, fuel)

-- Screen the entire finite stream, including trailing bytes, before decoding.
private def readProposal : IO (Except String String) := do
  try
    let input ← IO.getStdin
    let mut data := ByteArray.empty
    for _ in [:57] do
      let chunk ← input.read (57 - data.size).toUSize
      if chunk.isEmpty then break
      data := data ++ chunk
      if data.size > 56 then return .error "proposal_too_large"
    let some s := String.fromUTF8? data | return .error "malformed_proposal"
    return .ok (s.dropSuffix "\n").toString
  catch _ =>
    return .error "proposal_io"

private def check (key : String) (out : Bytes) (assigned : Nat)
    (input : Except String String) : Except String Unit := do
  let s ← input
  let [tag, body] := s.splitOn "/" | throw "malformed_proposal"
  let [code, budget] := body.splitOn ":" | throw "malformed_proposal"
  unless (code.length == 8 || code.length == 16) && lowerHex code &&
      budget.length == 1 do throw "malformed_proposal"
  let some fuel := budget.toNat? | throw "malformed_proposal"
  unless tag == key do throw "stale_task"
  if fuel > 2 then throw "over_budget"
  unless code == hex out do throw "wrong_bytes"
  unless fuel == assigned do throw "wrong_fuel"

private def report (key : Option String) (reason : Option String) (selection : String)
    (plan : Option (Bytes × Nat)) (matched : Option Bool := none) : IO UInt32 := do
  let payload := plan.map fun (bs, n) =>
    Json.mkObj [("hex", toJson (hex bs)), ("fuel", toJson n)]
  let status := if reason.isSome then "refused" else "accepted"
  IO.println (Json.mkObj [
    ("status", toJson status), ("reason", toJson reason), ("task", toJson key),
    ("matched", toJson matched), ("selection", toJson selection), ("plan", toJson payload)]).compress
  return if plan.isNone then 2 else if reason.isSome then 1 else 0

def run (args : List String) : IO UInt32 := do
  let key :: flags := args | return ← report none (some "usage") "none" none
  unless flags == [] || flags == ["--proposal"] || flags == ["--rollback"] ||
      flags == ["--proposal", "--rollback"] do
    return ← report none (some "usage") "none" none
  let (live, fuel) ← match parseTask key with
    | .ok task => pure task
    | .error e => return ← report none (some e) "none" none
  let some (out, assigned) := RV64.recompile source live fuel
    | return ← report (some key) (some "insufficient_fuel") "none" none
  let offered := flags.contains "--proposal"
  let mut reason := none
  if offered then
    if let .error e := check key out assigned (← readProposal) then
      reason := some e
  let matched := if offered then some reason.isNone else none
  -- A local veto restores the admitted source before emitting any plan.
  if flags.contains "--rollback" then
    return ← report (some key) (reason.orElse fun _ => some "rollback")
      "rollback" (some (source, fuel)) matched
  -- Even on a match, emit only Lean's result. Never execute an offer.
  report (some key) reason (if live then "original" else "reference") (some (out, assigned)) matched

end ThresholdPlan

def main (args : List String) : IO UInt32 := ThresholdPlan.run args
