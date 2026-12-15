#!/usr/bin/env bash
# Offline demonstration for the pinned checkout. Run from the repository root.
set -euo pipefail

# Supply dependencies in order, with open declarations scoped to each section.
demo_source() {
  local module
  for module in AxiomLang/{Core,Surface} AxiomVM/{VM,Encoding} \
      AxiomLang/Recompile{Prefix,Sweep,Admission,Wasm,WasmWide,WasmSelect}; do
    echo section
    sed '/^import /d' "src/$module.lean" || return 1
    echo
    echo end
  done
  echo 'open Recompile Recompile.Wasm Recompile.Wasm.Wide'
  echo 'namespace Evaluation'
  grep -E '^private def (policy|zeroRef|zero|pair|padded|truncated) :' tests/RecompileWasmSelect.lean || return 1
  cat <<'LEAN'
#eval show IO Unit from do
  for p in [zeroRef, zero, (zero.1, 5), pair, padded, truncated] do
    let ok := accepts policy zeroRef p
    let chosen := Wide.select policy zeroRef p
    unless chosen == (if ok then p else zeroRef) do
      throw (IO.userError "unexpected selection")
    let spare := (monitor policy p).map Prod.snd
    let k := spare.map toString |>.getD "null"
    IO.println s!"row [{p.1},{p.2},{k},{ok},{chosen.2}]"
end Evaluation
LEAN
}

if ! output=$(demo_source | lean -DwarningAsError=true --stdin); then
  printf '%s\n' "$output" >&2
  exit 1
fi

node --input-type=module - "$output" <<'JS'
import assert from 'node:assert/strict'
const output = process.argv[2]
const rows = output.split('\n').filter(line => line.startsWith('row ')).map(line => JSON.parse(line.slice(4)))

// Check the entire module against known instructions before instantiation.
const header = Buffer.from('0061736d010000000105016000017f03020100070501016600000a', 'hex')
const frame = ops => [...header, ops.length + 4, 1, ops.length + 2, 0, ...ops, 11]
const literal = frame([65, 0])
// Fixture, module, input fuel, spare fuel, acceptance, selected fuel.
const expected = [
  ['reference', frame([65, 1, 65, 127, 106, 65, 0, 106]), 8, 3, false, 8],
  ['fold', literal, 4, 3, true, 4],
  ['extra', literal, 5, 4, false, 8],
  ['pair', frame([65, 0, 65, 0, 106]), 6, 3, false, 8],
  ['padded', frame([65, 128, 0]), 4, null, false, 8],
  ['truncated', literal.slice(0, -1), 4, null, false, 8],
]
assert.equal(rows.length, expected.length)
console.log('case bytes valid f fuel spare decision selectedFuel')
for (const [i, row] of rows.entries()) {
  const [name, ...want] = expected[i]
  assert.deepEqual(row, want, name)
  const [bytes, fuel, spare, accepted, selected] = row
  const wasm = Uint8Array.from(bytes)
  const valid = WebAssembly.validate(wasm)
  assert.equal(valid, name !== 'truncated')
  const value = valid ? new WebAssembly.Instance(new WebAssembly.Module(wasm)).exports.f() : '-'
  if (valid) assert.equal(value, 0)
  console.log(name, bytes.length, valid, value, fuel, spare ?? '-', accepted ? 'accept' : 'keep', selected)
}
JS
