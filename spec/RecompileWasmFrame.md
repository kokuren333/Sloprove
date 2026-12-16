# Watris section framing · 2026-12-16

The new checker binds the fixed data edit to two complete version 1 files
at the section level. The input data section occupies [2391,2912) and
the output data section occupies [2391,2633). Both files have the same
2391 prefix bytes and the same 75 suffix bytes. The admitted prefix and
suffix now have to parse exactly.

## Evidence and decision

Checked both primary works on 2026-12-16.

- [WebAssembly Core 3.0, sections and modules](https://webassembly.github.io/spec/core/binary/modules.html)
  requires the declared size to match the payload. The module production
  requires section 12 when code contains data indices. Refuse section 12
  everywhere and reserve exactly one slot for section 11. Only a separate
  well-formedness result would let a caller conclude that code cannot use
  a data index. The [integer grammar](https://webassembly.github.io/spec/core/binary/values.html#integers)
  permits some padded encodings. This profile declines them.
- [Bytecode Alliance wasmparser, parser.rs, lines 788–887](https://docs.rs/wasmparser/latest/src/wasmparser/parser.rs.html#788-887)
  reads the ID and unsigned size, checks the end against an enclosing
  limit and dispatches data count separately. Apply the same boundary
  principle twice, using the proposed start of data and EOF as hard
  limits. An overlong payload fails even if its bytes exist across the
  cut. Payload readers and engine checks remain separate obligations.

A fixed offset alone missed a changed length at input byte 174 that
extended code one byte into data. A raw byte search would reject the
synthetic case with embedded `0x0c` and `0x0b`. Instead, walk whole
sections on either side of the exact data encodings already checked by
`Watris.propose`. Reuse the common surrounding bytes for the candidate.

## Guarantee

In `AxiomProofs.Recompile.Wasm.Frame`, `size_sound` witnesses the exact
one or two minimal unsigned LEB digits and remainder. `walk_sound`
constructs a `Slice` derivation ending on empty input, with the number
of section IDs plus unused slots equal to the initial budget. `excluded`
rules out IDs 11 and 12 in either slice. `surrounds_sound` joins the two
walks with one data slot and proves the header, ID counts and 32-section
cap. Standard IDs are strictly increasing in the subset 1, 2, 3, 5, 6,
7, 8, 10, 11. Only custom sections with the exact length-prefixed name
`target_features` can follow data. Their remaining bytes are uninterpreted.

`verify_sound` combines this envelope with `Zero.propose_sound`.
`DataAt` ties each entire file to its own size field and data payload
(518 and 239 bytes), sharing both outside slices and both retained
payloads. The two modeled plans finish with the same memory given the
checked evidence and snapshot. The theorem quantifies over accepted
pairs. Pinning the specific files is a separate hash check.

**Limits.** No proof yet decodes the vector and offset expressions
into active writes or derives the memory type and minimum from imports.
Section payloads can be malformed despite successful framing. Require
independent validation of both files, no relevant index observations or
passive reads, exclusive initialization and a fresh zero span [6800,7072).
The Product imported-memory contract requires the **entire memory** to
be zero. Retain that stronger contract for CLI use. No proof covers the
host, hashes, I/O, CLI, validation, start, gameplay, timing or fallback.
Unknown evidence must stop publication.

## Reproduction and handoff

Use Lean 4.36.0 and jq 1.8.1 from the repository root. The
[fixture provenance and rebuild commands](RecompileWasmZero.md#certificate-and-reproduction)
pin [Watris at a79314df03c7c859239f81a3958152c09c3aeaf9](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris/src),
Clang and LLD 20, and Binaryen 119. Reuse the
[sloprove-wasm-v1 certificate](Recompile.json) at `wasm_zero.certificate`,
pass `elide-zero-active-v1`. The additional checks and theorem names
are under `wasm_frame` and `proofs`. No change to the older proposal API.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmFrame
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileWasmFrame.lean
env -u SLOPROVE_WASM_FIXTURES lake env lean -DwarningAsError=true --run tests/RecompileWasmFrame.lean
```

For the optional pinned comparison set `SLOPROVE_WASM_FIXTURES` to the
supplied directory. The final command is the explicit checker interface
for a caller asserting all three facts. It uses a zero snapshot and
reads at most 2988 and 2709 bytes. A missing directory, missing flag,
wrong length or declined pair gives a nonzero exit in this mode. Only
the no-argument regression run can skip the optional files.

```sh
set -eo pipefail
jq -r '.wasm_zero.certificate | (.input_sha256 + "  original.wasm"), (.output_sha256 + "  pilot.wasm")' spec/Recompile.json |
  (cd "$SLOPROVE_WASM_FIXTURES" && sha256sum -c -)
lake env lean -DwarningAsError=true --run tests/RecompileWasmFrame.lean
lake env lean -DwarningAsError=true --run tests/RecompileWasmFrame.lean --check-pair --fresh-zero --no-passive-reads --no-index-uses
```

Targeted runs passed on 2026-12-16. Changing the trailing custom ID
to 12 at 2912 and 2633 together passed the earlier proposal comparison
and failed the new check. Paired changes to code length, preamble,
custom name and suffix length also failed. Standalone controls include
truncated sizes and payloads, duplicate data, unsupported IDs, order,
embedded headers and the 32 versus 33 section limit.

Product can call `Recompile.Wasm.Frame.verify` with an actual snapshot
and the exact proposed bytes. Evaluation can report unchanged file
sizes of 2987 and 2708 bytes, a 279-byte saving and a nine-byte loss
to zero-filled Binaryen (2699). The normal Binaryen file is 2980 bytes.
No new size gain or execution result. Keep trace comparisons and LLVM
measurements separate. The next proof should decode both data vectors.
