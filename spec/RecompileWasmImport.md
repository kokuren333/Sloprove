# Watris memory bounds from import bytes · 2026-12-16

The [reader](../src/AxiomLang/RecompileWasmImport.lean) derives a one-page
minimum and maximum for imported memory 0 from the shared prefix. The
[proof](../proofs/AxiomProofs/RecompileWasmImport.lean) connects this
declaration to both [ordered data plans](RecompileWasmData.md).
The retained writes end at 6729 and 6792. The omitted write ends at
6800 + 272 = 7072 ≤ 65536. All ends are exclusive.

## Evidence and choice

Checked two independent primary works on 2026-12-16.

- [WebAssembly Core 3.0 import section](https://webassembly.github.io/spec/core/binary/modules.html#binary-importsec)
  gives each section 2 entry two names and an external type. In the
  [binary type grammar](https://webassembly.github.io/spec/core/binary/types.html#binary-limits)
  tag 00 introduces a function type index, tag 02 introduces memory and
  flag 01 gives i32 addressing with both limits. Follow the two name
  boundaries and require the final maximum to exhaust the vector.
- [Bytecode Alliance wasmparser memory reader](https://raw.githubusercontent.com/bytecodealliance/wasm-tools/main/crates/wasmparser/src/readers/core/memories.rs)
  tests distinct maximum, shared, memory64 and custom page flags before
  reading the limits. Its [MemoryType definition](https://raw.githubusercontent.com/bytecodealliance/wasm-tools/main/crates/wasmparser/src/readers/core/types.rs)
  gives a default page of 65536 bytes. Require flag 01 exactly. Testing
  only the maximum bit would also admit 03, 05 and 09.

Both pinned files begin with the same 160 bytes. After the preamble,
the type section occupies [8,46), with 36 opaque payload bytes.
Imports occupy [46,132), with 84 payload bytes. Byte 48 gives seven
entries. Six env functions fill [49,117), then env.memory fills
[117,132). Its descriptor is `02 01 01 01` at [128,132). Only single
unsigned digits and ASCII function fields are supported. The reader
probes at most 85 bytes for a standalone vector and reads the first
132 bytes for the declaration. Pair and section limits remain those
of [framing](RecompileWasmFrame.md) and the data checker.

A substring search accepts a decoy in a function name even when byte
130 says zero minimum. Checking four fixed offsets also fails. Setting
byte 120 to ten absorbs the descriptor into the final name. Setting
byte 9 to 122 absorbs the entire import section into the type payload.
These paired edits preserve the old data check and fail the new one.

## Guarantee and limits

In `AxiomProofs.Recompile.Wasm.Import`, `functions_sound` derives exactly
the consumed function entries and remaining bytes. `decode_sound`
derives the complete seven-entry vector with one memory import.
`minimum_sound` ties that vector to the start of the file.
`descriptor_exact` locates the four bytes. `reject_descriptor` proves
that a mismatch on either side forces refusal for every snapshot and
evidence value.

`plans_sound` uses `Data.plans_sound` and equality of the shared prefix
to transfer the declaration to the output. It proves every decoded
write fits the declared capacity and both plans successfully initialize
the same modeled memory. It checks the snapshot only over [6800,7072).
The type payload, function signatures, possible defined memories and
code remain uninterpreted. Validate both files independently. Require
a compatible actual memory, exclusive initialization, explicit
`fresh_zero`, no passive reads and no segment index observations.
Keep Product's stronger whole-memory freshness requirement. Refuse
missing obligations. No execution or fallback is authorized.

## Reproduction and handoff

Use Lean 4.36.0 and jq 1.8.1 from the repository root. The
[test](../tests/RecompileWasmImport.lean) builds synthetic byte lists
in memory. The synthetic type payload is opaque and makes no validity
claim. Only the no-argument regression skips absent optional fixtures.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmImport
env -u SLOPROVE_WASM_FIXTURES lake env lean -DwarningAsError=true --run tests/RecompileWasmImport.lean
```

For the pinned comparison set `SLOPROVE_WASM_FIXTURES` to the supplied
directory. See [Watris at a79314df03c7c859239f81a3958152c09c3aeaf9](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris/src)
and the [SHA-256 pins, Clang and LLD 20 build and Binaryen 119 comparison](RecompileWasmZero.md#certificate-and-reproduction).

```sh
set -eo pipefail
jq -r '.wasm_zero.certificate | (.input_sha256 + "  original.wasm"), (.output_sha256 + "  pilot.wasm")' spec/Recompile.json |
  (cd "$SLOPROVE_WASM_FIXTURES" && sha256sum -c -)
lake env lean -DwarningAsError=true --run tests/RecompileWasmImport.lean
lake env lean -DwarningAsError=true --run tests/RecompileWasmImport.lean --check-pair --fresh-zero --no-passive-reads --no-index-uses --compatible-memory --exclusive-initialization
```

Targeted checks passed on 2026-12-16. The regression refused 17 paired
single-byte edits plus the decoy on each pair. Standalone tests refused
all 84 shorter vector lengths and trailing bytes. Each missing assertion
and the absent fixture environment gave exit 1 in explicit mode. The
CLI uses a zero snapshot and reads at most 2988 and 2709 bytes.
Assertions, I/O, hashes, validation, engines, start and traces remain
external. No whole-module equivalence follows.

Product can call `Recompile.Wasm.Import.plans?` with evidence, the
snapshot and both files. Success returns minimum pages and both plans.
Keep [wasm_zero.certificate](Recompile.json) for `sloprove-wasm-v1`,
pass `elide-zero-active-v1`. Apply the additional `wasm_import` checks
and scope only after this stronger check. Next bind the external
checker response to both complete files and the evidence it used.

The pinned result remains 2987 → 2708 file bytes and 497 → 225 active
payload bytes. The pilot beats normal Binaryen by 272 file bytes and
loses to zero-filled Binaryen by nine under the stronger assumption.
This proof adds no size gain or speed measurement.
