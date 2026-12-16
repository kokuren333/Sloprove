# Sloprove Optimizer v0.1 for Wasm

The [launcher](sloprove.py) applies [elide-zero-active-v1](wasm_size.py)
to a version 1 binary. See the [Watris invocation](README.md#v01-wasm-size-pass).
Only the fixed Watris layout can produce a changed file.
**Supply `--fresh-zero` only when every imported memory byte is zero immediately before
active initialization on every use.** A host that reuses dirty pages can
observe different results before any export runs. If the host is unknown,
leave the flag off. The launcher refuses a dependent rewrite.

## Contract

- A regular input file of at most 1,048,576 bytes. At most 32 sections,
  128 function and memory imports combined, 1,024 data records, and five
  bytes per decoded 32-bit LEB. A separate Node process calls
  `WebAssembly.validate` on each binary via stdin, with five seconds per
  check. The CLI never compiles an instance, invokes exports or runs a start
  function. Node checks the code, types and other unchanged sections.
- Standard section IDs 1, 2, 3, 5, 6, 7, 8, 10 and 11 in order, plus
  opaque `target_features` custom sections. Refuse tables, elements, data
  count, relocation or name metadata, other custom sections and unknown IDs.
  Require exactly one unshared memory32 with 64 KiB pages. If present,
  section 5 must declare one memory. Limits flags must be 0 or 1.
- All data records must be active, with implicit or explicit memory zero
  and a single `i32.const` followed by `end`. Interpret the offset as
  unsigned. Check each offset plus length without wrap against the declared
  minimum in bytes. This rejects writes that could trap even if a particular
  host supplies a larger memory. Earlier writes stay in their original order.
- The Python pass proposes removing just the last record when its nonempty payload is all zero and
  its half-open byte interval misses every earlier write. The initial
  zeros therefore survive until that write. Earlier overlaps with each
  other are left intact. Re-encode the vector count and section size,
  omitting an empty data section. Keep all other bytes including code.
  Earlier indices do not move. Validated code without section 12 cannot
  reference a data index under the [binary grammar](https://webassembly.github.io/spec/core/binary/modules.html).
- The intended observation covers core initialization and subsequent
  behavior with the same host under these assumptions. It excludes binary
  inspection, debugging metadata, resource exhaustion, metering and timing.
  Engine validation checks well-formedness and typing. It cannot establish
  host state or equivalence. The earlier Lean sum proof has a different grammar.

## Lean acceptance

Install no packages at runtime. Use the local Lean 4.36.0 executable built
at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [source pins](watris_gate.py)
identify ten Lean modules in import order. Supply the local snapshot under
`gate/proofsrc` in the fixture directory or point `SLOPROVE_WASM_PROOFS`
directly at its module root. For a separate export of research revision
`a86b4196aee71486a633df3231eefb68f76b4834`, the root must contain
`AxiomLang/` and `AxiomVM/` from `src/` and `AxiomProofs/` from `proofs/`.
Only the listed .lean files are needed. This product checkout lacks that Git
object. The revision names the supplied snapshot. SHA-256 pins identify the
reviewed bytes and do not independently authenticate their Git ancestry.

The launcher checks each source and the [wrapper](WatrisGate.lean) against
its pin before compiling any module. It stages the checked bytes in a fresh
directory under product, ignores prebuilt objects and the caller's Lean import
path, and rebuilds with warnings as errors. Source reads probe one byte past
64 KiB. The Lean phase has a shared 60-second subprocess budget. Use trusted
local tools and a trusted checkout. The wrapper checks the reported axioms of
`AxiomProofs.Recompile.Wasm.Zero.propose_sound` against the repository list.

For changes the CLI checks one imported memory with minimum one page and
data sections at [2391, 2912) and [2391, 2633) in the validated pair. The
wrapper reads exactly 2,987 + 2,708 bytes from stdin with one extra byte
of lookahead. It calls `Recompile.Wasm.Zero.Watris.propose` with the
required evidence and a zero memory model, and compares every candidate
byte. The proposal fixes the three active headers, preserves 169 and 56
payload bytes and removes 272 zeros at offset 6800. Before reserving either
destination Python requires successful exit and an exact response containing
the revision, contract and both byte strings. A prior receipt cannot
authorize a change. Missing sources, a mismatch, timeout or absent evidence refuse the
change. This includes the 2,980-byte ordinary Oz build, outside this layout.

The theorem gives fixed-layout reconstruction and a common successful
initialization outcome in the ordered-write model. Python and Node establish
the surrounding section boundaries, memory declaration and exclusion of
data consumers. The caller asserts freshness. The theorem does not verify
those steps, the wrapper, the CLI or execution of the whole game.

## Output and interchange

Use fresh file names in trusted directories on Linux. Input symlinks, existing
destinations including dangling symlinks, and aliased output and report names
are rejected. The CLI preflights both destinations, then opens them exclusively
before writing. The pair is not atomic. Concurrent changes, interruptions
and I/O failures can leave incomplete new files. Check the exit code.

| Exit | Status | Result |
| --- | --- | --- |
| 0 | `optimized` | Smaller validated binary after independent Lean acceptance and JSON on stdout. |
| 0 | `unchanged` | Byte-identical copy for absent data or no nonempty final zero payload in the supported profile. |
| 1 | `refused` | Invalid input, unsupported profile, unsafe candidate, missing promise, failed Lean check or unsupported speed objective. No destinations created. |
| 2 | `error` | File or validator error. Argument errors use argparse on stderr. |

On success `--report` creates the same JSON as stdout. Join
`schema=sloprove-wasm-v1` and `pass=elide-zero-active-v1` using **both**
`input_sha256` and `output_sha256`, `input_bytes`, `output_bytes` and
`assumptions.fresh_zero`. Check `status` and `assumptions.requires_fresh_zero`
before comparing `saved_bytes`. The flag records the caller's assertion.
`checks` describes both validations, memory and segment facts, including
the zero-based `removed.index`, offset and record versus payload bytes.
`checks.lean` is null for an identical copy. An optimized row includes
the two hashes again, the host and module evidence, theorem, snapshot,
toolchain, checker hash and limits. The closure hash is SHA-256 of the ten
concatenated raw source digests in import order. The report is an unsigned
record. Recheck the pair to establish acceptance independently.
`limits` and `proof_scope` travel with the row. A separate replay must
establish any empirical trace claim. No speed measurement is inferred.

## Recheck an optimized pair

Run the [two commands in the quickstart](README.md#v01-wasm-size-pass)
with the host promise above. The second command takes the original first,
then the candidate. Supply the existing report with `--report` and assert
`--fresh-zero` again. A report alone cannot establish the host state.

The command reads three regular files without following final symlinks.
The same binary size and Node limits apply on each side. The reader caps
the report at 8,192 bytes of UTF-8 JSON and rejects duplicate object keys
at every level, floats and nonfinite numbers. The CLI validates both
modules, compares the candidate with the structural rewrite and checks
the supplied bytes with a fresh pinned Lean build under the same 60-second
budget. Only a changed pair qualifies. Every v1 field, including the proof
revision, hashes, limits and scope, must match the reconstructed report
in type and value. Key order and whitespace may vary. Extra fields fail.

Exit 0 prints a JSON object with `status` set to `verified` and the rebuilt
row under `report`. Exit 1 means refusal and exit 2 indicates a tool, I/O or
usage error as above. There are no output files. The Lean build still uses
a disposable directory under `product/`. Acceptance applies to the bytes
read during this invocation. It authenticates neither the producer nor the
origin of a pair. Check known fixture pins separately when identity matters.

## One command check

From the repository root with Python 3, Node and the Lean setup above, run

```sh
python3 -B product/wasm_smoke.py
```

[Tests](wasm_smoke.py) use disposable files under product. Synthetic
modules are checked without instantiation. Without a proof snapshot,
the synthetic test requires refusal. With it, a second valid layout with
different retained bytes must pass and a one-byte mismatch must fail.
For the upstream checks set
`SLOPROVE_WASM_FIXTURES` to the directory of seven Wasm files named in
[the pin list](wasm_fixtures.json). The default is the local wasm-pilot
fixture directory under slop-astra in the home directory. If neither is
available, only the upstream checks skip. An explicitly configured missing
directory, partial set or changed hash fails.

The CLI output must equal the pinned pilot byte for byte. The separate
[Node test](wasm_replay.mjs) rechecks each supplied binary's SHA-256 in
memory before instantiating those exact bytes. The test has a 20-second
timeout, a 4,096-byte per-file cap and one fixed page per Watris instance.
It never runs the CLI output. All four Watris variants get identical
headless inputs for seeds 0, 1, 287 and 1031. Seed zero is idle. The
others use the same 32-bit linear congruential sequence, advancing once
for start and once per update. The test clears the framebuffer per update,
records ordered host calls, arguments, draw colors, pointed-to data and disk
results, and compares every memory byte and call trace at instantiation,
after start and after each of 1,024 updates per seed. It also compares export
returns. Each pinned trace hash covers the successive full pages and JSON
call lists including instantiation. A separate dirty-byte control must diverge.

This checks a deterministic shim with per-instance disk state. It excludes
rendering, sound playback, real devices, unobserved internal state and
untried inputs. For LLVM the test compares each exported function against
an independent iterative recurrence for 0 through 20. No lit run or timing.

## Rebuild the comparison

The public sources are [Watris](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris/src)
at `a79314df03c7c859239f81a3958152c09c3aeaf9` and
[LLVM Shootout fib2](https://github.com/llvm/llvm-test-suite/blob/991f4160d4d6019d00064127d0a50ef905cc057e/SingleSource/Benchmarks/Shootout/fib2.c)
at `991f4160d4d6019d00064127d0a50ef905cc057e`. Keep their licenses with the
local inputs. The build used Clang 20.0.0git and wasm-ld 20.0.0 at
`50866e84d1da8462aeb96607bf6d9e5bbd5869c5`, the matching Emscripten sysroot
headers and Binaryen 119 (`version_119-69-g34906bfbc`). Tests used Python
3.14.4 and Node 26.13.1 on Linux x86-64.

Use a read-only source directory `SRC` containing Watris main.c, utils.c,
utils.h, wasm4.h and LLVM fib2.c. Set `SYSROOT` to the Emscripten sysroot
and `BUILD` to a new empty local directory separate from the supplied
fixtures. From the repository root, the build commands are

```sh
clang-20 --target=wasm32 -ffreestanding -nostdlib -DNDEBUG -Oz -flto \
  "$SRC/main.c" "$SRC/utils.c" \
  -Wl,-zstack-size=1024,--no-entry,--import-memory,--initial-memory=65536,--max-memory=65536,--global-base=6560,--strip-all,--gc-sections,--lto-O3 \
  -o "$BUILD/original.wasm"
wasm-opt -Oz --strip-producers "$BUILD/original.wasm" -o "$BUILD/normal.wasm"
wasm-opt -Oz --zero-filled-memory --strip-producers "$BUILD/original.wasm" -o "$BUILD/binaryen.wasm"
python3 -B product/sloprove.py optimize "$BUILD/original.wasm" --target wasm --objective size \
  --fresh-zero -o "$BUILD/pilot.wasm" --report "$BUILD/result.json"
for level in O2 Oz
do
  clang-20 --target=wasm32 -ffreestanding -nostdlib --sysroot="$SYSROOT" "-$level" \
    "$SRC/fib2.c" -Wl,--no-entry,--export=fib,--strip-all -o "$BUILD/fib2-$level.wasm"
done
wasm-opt -Oz "$BUILD/fib2-O2.wasm" -o "$BUILD/fib2-binaryen.wasm"
```

Compare SHA-256 values to [the pin list](wasm_fixtures.json). The exported
LLVM kernel uses linker garbage collection to drop main. The [evidence](EVIDENCE.md)
records the observed sizes, controls and proof request.
