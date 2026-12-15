import AxiomLang.RecompileWasmWide
import Lean.Data.Json

open Lean Recompile Recompile.Wasm

namespace Optimizer

private def policy : Contract :=
  { maxStack := 3, maxAbs := 20000, allowReplacement := true, observeSteps := false }

private def maxBytes := 155
private def fuel := 81

private def limits := Json.mkObj [
  ("max_input_bytes", toJson maxBytes), ("max_stack", toJson policy.maxStack),
  ("max_abs", toJson policy.maxAbs), ("source_fuel", toJson fuel),
  ("allow_replacement", toJson policy.allowReplacement),
  ("observe_steps", toJson policy.observeSteps)]

private def report (code : UInt32) (reason : Option String) (size : Option Nat)
    (output : Option Nat := none) (result : Option Int := none)
    (assigned : Option Nat := none) (written := false) : IO UInt32 := do
  let status := if code == 0 then "accepted" else if code == 1 then "refused" else "error"
  let json := Json.mkObj [
    ("status", toJson status), ("reason", toJson reason), ("limits", limits),
    ("input_bytes", toJson size), ("output_bytes", toJson output),
    ("result", toJson result), ("output_fuel", toJson assigned), ("written", toJson written)]
  IO.println json.compress
  return code

private def optimize (src : System.FilePath) (dst : Option System.FilePath) : IO UInt32 := do
  let info ← src.metadata
  unless info.type == .file do
    return ← report 2 (some "regular_file_required") none
  let n := info.byteSize.toNat
  if n > maxBytes then
    return ← report 1 (some "too_large") (some n)
  -- Bound the read even if the file grows after the metadata check.
  let input ← IO.FS.withFile src .read fun h => h.read (maxBytes + 1).toUSize
  unless input.size == n do
    return ← report 2 (some "input_size_changed") (some input.size)
  let bytes := input.data.toList
  let some (out, assigned) := Wide.recompile policy fuel bytes
    | let reason := if (Wide.lift bytes).isSome then "vm_limits" else "unsupported_module"
      return ← report 1 (some reason) (some n)
  -- Read the signed value from the selected literal only.
  let some value := Wide.run out
    | return ← report 2 (some "invalid_output") (some n)
  if let some path := dst then
    try
      IO.FS.withFile path .writeNew fun h => do
        h.write ⟨out.toArray⟩
        h.flush
    catch e =>
      let reason := match e with
        | .alreadyExists .. => "output_exists"
        | _ => "output_error"
      return ← report 2 (some reason) (some n)
  report 0 none (some n) (some out.length) (some value) (some assigned) dst.isSome

private def usage :=
  "Sloprove Optimizer INPUT.wasm [-o NEW.wasm]\n" ++
  "Owned canonical f() -> i32 constant sums only. Reports JSON. No Wasm execution.\n" ++
  "Assumes replacement permission and unobserved steps. No file written without -o."

def run (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] | ["-h"] => IO.println usage; return 0
    | [src] => if !src.startsWith "-" then return ← optimize src none
    | [src, "-o", dst] =>
      if !src.startsWith "-" && !dst.startsWith "-" then
        return ← optimize src (some dst)
    | _ => pure ()
    IO.eprintln usage
    report 2 (some "usage") none
  catch _ =>
    report 2 (some "input_error") none

end Optimizer

def main (args : List String) : IO UInt32 := Optimizer.run args
