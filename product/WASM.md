# Sloprove Optimizer v0.1 for Wasm

The [launcher](sloprove.py) applies [elide-zero-active-v1](wasm_size.py)
to a version 1 binary. See the [Watris invocation](README.md#v01-wasm-size-pass).
The default contract for a defined memory needs no flag. **For an imported
memory, supply `--fresh-zero` only when every byte is zero immediately before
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
- Remove just the last record when its nonempty payload is all zero and
  its half-open byte interval misses every earlier write. The initial
  zeros therefore survive until that write. Earlier overlaps with each
  other are left intact. Re-encode the vector count and section size,
  omitting an empty data section. Keep all other bytes including code.
  Earlier indices do not move. Validated code without section 12 cannot
  reference a data index under the [binary grammar](https://webassembly.github.io/spec/core/binary/modules.html).
- The intended observation covers core initialization and subsequent
  behavior with the same host under these assumptions. It excludes binary
  inspection, debugging metadata, resource exhaustion, metering and timing.
  **No Lean proof covers this transform, its parser or the CLI.** Engine
  validation checks well-formedness and typing. It cannot establish host
  state or equivalence. The earlier Lean sum proof has a different grammar.

## Output and interchange

Use fresh file names in trusted directories on Linux. Input symlinks, existing
destinations including dangling symlinks, and aliased output and report names
are rejected. The CLI preflights both destinations, then opens them exclusively
before writing. The pair is not atomic. Concurrent changes, interruptions
and I/O failures can leave incomplete new files. Check the exit code.

| Exit | Status | Result |
| --- | --- | --- |
| 0 | `optimized` | Smaller validated binary and JSON on stdout. |
| 0 | `unchanged` | Byte-identical copy for absent data or no nonempty final zero payload in the supported profile. |
| 1 | `refused` | Invalid input, unsupported profile, unsafe candidate, missing host promise or unsupported speed objective. No files created. |
| 2 | `error` | File or validator error. Argument errors use argparse on stderr. |

On success `--report` creates the same JSON as stdout. Join
`schema=sloprove-wasm-v1` and `pass=elide-zero-active-v1` using **both**
`input_sha256` and `output_sha256`, `input_bytes`, `output_bytes` and
`assumptions.fresh_zero`. Check `status` and `assumptions.requires_fresh_zero`
before comparing `saved_bytes`. The flag records the caller's assertion.
`checks` describes both validations, memory and segment facts, including
the zero-based `removed.index`, offset and record versus payload bytes.
`limits` and `proof_scope` travel with the row. A separate replay must
establish any empirical trace claim. No speed measurement is inferred.

## One command check

From the repository root with Python 3 and Node on PATH, run

```sh
python3 -B product/wasm_smoke.py
```

[Tests](wasm_smoke.py) use disposable files under product. Synthetic
modules are only parsed and validated. For the upstream checks set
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
