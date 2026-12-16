# Watris data vectors · 2026-12-16

For every pair accepted by `Recompile.Wasm.Frame.verify`, Lean now
derives both ordered plans from section 11. The decoder reads the
original vector at [2394,2912) and the candidate at [2394,2633).
The section proof supplies the boundaries. The count, expressions and
lengths inside each vector determine the writes.

| Index | File payload | Memory 0 | Result |
|---|---|---|---|
| 0 | [2402,2571) | [6560,6729) | Retain all 169 bytes |
| 1 | [2577,2633) | [6736,6792) | Retain all 56 bytes |
| 2 | [2640,2912) | [6800,7072) | Remove 272 zero bytes |

## Evidence and decision

Checked these primary sources on 2026-12-16.

- [WebAssembly Core 3.0 data section](https://webassembly.github.io/spec/core/binary/modules.html#binary-datasec)
  gives flag zero an implicit memory index of zero, followed by an
  expression and a byte vector. The [integer grammar](https://webassembly.github.io/spec/core/binary/values.html#integers)
  uses signed digits for i32. A bare `0x7f` means −1 even though it
  means 127 as a length. Reject an unsigned offset reader. Accept
  `0xff 0x00` for 127 and decline negative or padded offsets.
- [WABT binary reader](https://raw.githubusercontent.com/WebAssembly/wabt/main/src/binary-reader.cc)
  in `ReadDataSection` reads the count and segment flags before deciding
  whether to read a memory index and initializer. `ReadSections` also
  checks exhaustion at lines 3099–3102. Adopt both checks. A matching
  number of segments alone can leave trailing bytes unaccounted for.
- [Walrus data reader](https://docs.rs/walrus/latest/src/walrus/module/data.rs.html#205-250)
  resolves active memory IDs and checks the offset type against memory
  width. Keep memory typing as a separate obligation. Neither a valid
  constant nor the known file positions establish the imported minimum.

## Guarantee and limits

The [decoder](../src/AxiomLang/RecompileWasmData.lean) accepts at most
518 vector bytes, three segments and 272 bytes per segment. Require
literal flag zero, i32.const, a minimal one- or two-byte nonnegative
signed immediate (0 through 8191), end and a minimal unsigned length.
An empty payload still produces a write in the ordered plan. The reader
declines passive and explicit-index segments and extended expressions.
Unsupported inputs may still be valid Wasm.

In [AxiomProofs.Recompile.Wasm.Data](../proofs/AxiomProofs/RecompileWasmData.lean),
`decode_sound` gives a byte grammar derivation for every successful
decode. The count equals the number of writes and each length equals
the payload consumed. Only the empty remainder closes the derivation.
`original_decode` and `pilot_decode` recover the exact plans for arbitrary
payloads of the specified lengths. `verify_decodes` uses
[Frame.verify_sound](RecompileWasmFrame.md) to prove that the two file
slices decode to those plans for every accepted pair.

`plans_sound` ties the returned plans to both complete vectors, the two
retained intervals, the final all-zero write and the same successful
`initMemory 65536` outcome. The checked snapshot must be zero throughout
[6800,7072). Keep Product's stronger whole-memory freshness requirement
for imports. Require independent validation, a compatible memory 0,
exclusive initialization, no passive reads and no index observations.
The proof does not establish these environmental facts or cover hashes,
I/O, an engine, start, gameplay, trace equality or whole-module equivalence.
Refuse unknown obligations. Acceptance authorizes no execution or fallback.

## Reproduction and handoff

Use Lean 4.36.0 from the repository root. The [test](../tests/RecompileWasmData.lean)
includes standalone positive and negative vectors and a synthetic pair.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmData
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileWasmData.lean
env -u SLOPROVE_WASM_FIXTURES lake env lean -DwarningAsError=true --run tests/RecompileWasmData.lean
```

For the pinned run set `SLOPROVE_WASM_FIXTURES` to the supplied directory.
Use jq 1.8.1 and the [existing certificate](Recompile.json) at
`wasm_zero.certificate`, schema `sloprove-wasm-v1`, pass
`elide-zero-active-v1`. The additional theorem scope is under `wasm_data`.
The [rebuild commands, SHA-256 pins and versions](RecompileWasmZero.md#certificate-and-reproduction)
cover [Watris at a79314df03c7c859239f81a3958152c09c3aeaf9](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris/src),
Clang and LLD 20 and Binaryen 119.

```sh
set -eo pipefail
jq -r '.wasm_zero.certificate | (.input_sha256 + "  original.wasm"), (.output_sha256 + "  pilot.wasm")' spec/Recompile.json |
  (cd "$SLOPROVE_WASM_FIXTURES" && sha256sum -c -)
lake env lean -DwarningAsError=true --run tests/RecompileWasmData.lean
lake env lean -DwarningAsError=true --run tests/RecompileWasmData.lean --check-pair --fresh-zero --no-passive-reads --no-index-uses
```

Targeted checks passed on 2026-12-16. Only the no-argument regression
mode skips absent optional fixtures. The explicit command uses a zero
snapshot and probes at most 2988 and 2709 bytes. Omitting the freshness
flag or fixture environment gave exit 1. Controls cover count, mode,
opcode, sign, terminator, truncation, trailing bytes, 272 versus 273
payload bytes and 518 versus 519 vector bytes. Changing file byte 2911
to one preserved decodability and failed the elision check.

Product can call `Recompile.Wasm.Data.plans?` with evidence, the actual
snapshot and both byte lists. Use the returned writes only on success.
For reporting, file sizes remain 2987 → 2708 bytes and active payload
sizes 497 → 225 bytes. The pilot saves 279 file bytes, beats normal
Binaryen by 272 and loses to zero-filled Binaryen by nine. No new size
or speed result. The next proof should bind the memory type and minimum
to import bytes. Keep pinned trace evidence and LLVM comparisons separate.
