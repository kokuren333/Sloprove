import AxiomProofs.RecompileWasmZero

open Recompile.Wasm.Zero

/-- info: 'AxiomProofs.Recompile.Wasm.Zero.propose_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AxiomProofs.Recompile.Wasm.Zero.propose_sound

private def contract := "a86b4196aee71486a633df3231eefb68f76b4834 fresh-zero active-only no-data-indices"

/-- The caller supplies the independently checked module facts and the host promise.
Echo the exact binary pair only after comparing the entire proposed target. -/
def main (args : List String) : IO UInt32 := do
  unless args == [contract] do return 1
  let stdin ← IO.getStdin
  let mut pair := ByteArray.empty
  for _ in [:5696] do
    let chunk ← stdin.read (5696 - pair.size).toUSize
    if chunk.isEmpty then break
    pair := pair ++ chunk
    if pair.size > 5695 then return 1
  unless pair.size == 5695 do return 1
  let source := (pair.extract 0 2987).data.toList
  let candidate := (pair.extract 2987 5695).data.toList
  unless Watris.propose (some required) (fun _ => 0) source == some candidate do return 1
  let stdout ← IO.getStdout
  stdout.write (("ACCEPT " ++ contract ++ "\n").toUTF8 ++ pair)
  return 0
