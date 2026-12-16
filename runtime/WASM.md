# Bounded WebAssembly data frames

From the repository root with Python 3.10+, Node and the repository's
Lean toolchain, set `SLOPROVE_WASM_FIXTURES` to the read-only fixture
directory. Use an unused destination. Only assert `--fresh-zero` if every
byte of the removed interval is guaranteed zero before initialization
and no other writer can intervene.

```sh
python3 -B runtime/wasm_ir.py "$SLOPROVE_WASM_FIXTURES/original.wasm" --elide-zero-active --fresh-zero -o runtime/smaller.wasm
```

Without the two switches, the CLI reconstructs the original bytes. Omit
`-o` for a report only. Input must be a regular file. Output creation is
exclusive. A refused transformation exits 2 with diagnostics on stderr
before creating the output. Do not commit generated modules.

[wasm_ir.py](wasm_ir.py) prints sorted `sloprove-wasm-v1` JSON. File and
memory ranges are half-open. The IR reports the **input**. Section byte
counts exclude the id and length. Body ranges exclude the size field
and include the locals and terminating end. Segment bytes are identified
by file range, count, SHA-256 and zero status. The IR keeps the payload
bytes in memory. `unsupported` reports reasons to withhold the pass during
inspection. In the Python API, `parse` only reads the structure. Use
`process` for checked output. It takes an optional pre-initialization
`snapshot` that must cover the memory minimum and be zero on the cut.
The CLI has no live host access. Its flag is an assertion.

## Supported input and checks

- Wasm binary v1 up to 65,536 bytes, 32 sections, 256 entries per decoded
  vector, 64 data segments, 256 UTF-8 bytes per name and five bytes per
  decoded LEB32. Function types use i32/i64. Imports are functions or
  memory. Globals use i32.const. Exports are functions, memory or globals.
  Tables, element, start, tag and data-count sections are refused.
  Custom sections round-trip. Only `target_features` is allowed on a cut.
- At most one unshared wasm32 memory with 64 KiB pages, minimum and
  optional maximum up to 65,536 pages. No allocation from the declared
  minimum. Every active write requires memory 0, flag 0, a nonnegative
  i32.const offset and its entire extent inside the minimum. Even an
  empty segment past the end is refused. Padded encodings round-trip,
  but the data frame must be canonical to transform.
- Node `WebAssembly.validate` checks the input and each distinct output
  separately, five seconds per call. No instantiation in the CLI. The
  code section is split into opaque function bodies. The binary module
  rule requiring a count for data indices in code, plus exclusion of other
  expression forms here, lets us rule out segment consumers without
  scanning instructions. A valid data count without consumers is also
  refused. Reject any overlap of a nonempty prior write with the proposed
  cut. Remove only the final nonempty all-zero segment, preserving all
  preceding indices and bytes. An empty data vector stays present.
- The pass sends both complete modules and numeric slice descriptors to
  [WasmFrame.lean](WasmFrame.lean) over stdin and argv. Lean runs with
  warnings as errors and a 15 second timeout. The checker re-encodes the
  data section length, count, offsets and payload lengths, regenerates
  the zero tail and compares both streams. A failure or missing checker
  blocks output.

## Memory bound and proof scope

`RuntimeFrame.memoryAtData` walks each stream from the v1 header to the
first data section, allowing at most 32 sections including that section.
It isolates each preceding payload by length, checks section order and
reads import and memory vectors to exhaustion. It skips length-delimited
names and reads function type indices. Exactly one imported or defined
memory must use flag 0 or 1. Both limits are checked when present.
Only the minimum supplies space. Other accepted payloads before data
remain opaque in Lean. The checks for UTF-8, custom metadata and sections
after data remain external.

The pass requires both decoded data starts to equal the proposed start
and both minima times 65,536 to equal the proposed byte bound. The JSON
field `checks.lean_min_bytes` reports that bound on a cut and is null on
a round trip. Watris has import section [46,132) with seven entries.
The final entry for `env.memory` ends in `02 01 01 01` at [128,132).
That gives one page at initialization. The data section starts at 2391
in both streams. With the minimum byte at 130 changed to zero, even
a maximum of one page cannot justify the cut.

`RuntimeFrame.checked_frame` proves a successful `check` binds the pair
to the same surrounding bytes and retained records with a bounded,
disjoint zero cut. `checked_byte` proves equality of the ordered byte
overlays at every address given the initial zero range.
`checked_initialization` combines these results with the two decoder
results and bounds **every** write by the decoded minimum.
`zero_minimum_refused` rules out acceptance for any proposed limit
when the decoder reads zero pages.

## Recovery of the encoded data

For any following bytes, `RuntimeFrame.Data.u32_encode` recovers every
encoded unsigned value below 2³² using the existing `Memory.u32` reader.
`offset_encode` recovers each encoded nonnegative offset below 2³¹.
The offset reader also checks the terminal sign bit. For example, the
bytes `c0 00 0b` give 64 followed by the end opcode. A terminal `40`
denotes −64 and falls outside the offset profile. The fifth group may
end at 7 for offsets or 15 for lengths. Both readers stop within five
bytes. Bounded padding can decode even when a cut would be refused.

`read_record` recovers the address and exact payload of a flag-zero
record, leaving the suffix intact. `read_section` isolates the body
by size, reads the count, and requires the records to exhaust that
body. `RuntimeFrame.checked_data` applies this to both complete streams
at the common data offset. The result is the two ordered lists used
by `checked_initialization` and the same remaining bytes. The section
size bound follows from the checked streams. The original count of at
most 64 and the offset bounds are explicit hypotheses supplied by the
runtime profile. Bare `check` does not enforce those two conditions.

The data decoder is a Lean specification. The CLI still checks the
reconstructed bytes. No theorem establishes correspondence with all
standard encodings, Python parsing, the host assertion, engine, I/O,
CLI, deployment, execution traces or performance. The model does not
observe individual writes, custom tooling or resource costs. The
published Research results at `a86b419` and `ab6bb3b` are separate
references. This lane imports only Std for the frame check.

## Reproduction and comparison

Run `python3 -B runtime/smoke.py --wasm` for the focused gate, also part
of `python3 -B runtime/smoke.py`. Synthetic modules exercise parsing,
validation and direct Lean checks without instantiation. One exercises
64 records and ends a one-byte write at the 2 GiB minimum without
allocating that memory. The optional
replay uses the environment directory or
the supervisor's default fixture directory when unset. If the
directory is absent, only the pinned checks skip. An existing directory
must contain all seven matching builds in [coverage.json](coverage.json).
The test binds the checked result to the exact pilot bytes before any
Wasm execution. It does not execute fixture scripts.

Tested with Python 3.14.4, Node v26.13.1, Lean 4.36.0. The following
compilation recipes record **fixture provenance** from the supplied build
notes. This run checked existing binaries. It did not fetch or rebuild
upstream code. The notes identify Clang 20 for Watris. Local wasm-ld
reported 20.0.0 and wasm-opt 119 (version_119-69-g34906bfbc). The current
default Clang reports 23.1.1. The exact fib2 compiler and sysroot builds
are unspecified. Use the hashes to detect any difference.

- [Watris at a79314df03c7c859239f81a3958152c09c3aeaf9](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris/src)
  uses main.c, utils.c and the two local headers.
  `clang --target=wasm32 -ffreestanding -nostdlib -DNDEBUG -Oz -flto main.c utils.c -Wl,-zstack-size=1024,--no-entry,--import-memory,--initial-memory=65536,--max-memory=65536,--global-base=6560,--strip-all,--gc-sections,--lto-O3 -o original.wasm`.
  Comparison commands were
  `wasm-opt -Oz --strip-producers original.wasm -o normal.wasm` and
  `wasm-opt -Oz --zero-filled-memory --strip-producers original.wasm -o binaryen.wasm`.
- [LLVM fib2 at 991f4160d4d6019d00064127d0a50ef905cc057e](https://github.com/llvm/llvm-test-suite/blob/991f4160d4d6019d00064127d0a50ef905cc057e/SingleSource/Benchmarks/Shootout/fib2.c)
  uses an Emscripten sysroot and linker garbage collection to isolate fib.
  `clang --target=wasm32 -ffreestanding -nostdlib --sysroot="$SYSROOT" -Oz fib2.c -Wl,--no-entry,--export=fib,--strip-all -o fib2-Oz.wasm`.
  Substitute O2 twice for the second build.
  `wasm-opt -Oz fib2-O2.wasm -o fib2-binaryen.wasm`.
  This is a function comparison only. No llvm-lit run.

[Replay](wasm_test.py) has a 15 second subprocess limit. It checks
instantiation, start and 128 updates on each of two schedules (idle and
a fixed 12-frame cycle). At every checkpoint it compares all 65,536
memory bytes, the disk and the ordered calls including arguments, draw
colors, pointed text or sprite bytes and disk transfer bytes and results.
The headless shim starts with a four-byte saved value of one and clears
the framebuffer before each update. At most 1,024 calls per checkpoint
and 1,024 disk bytes. No rendering, sound playback or timing comparison.
Separate dirty instantiation seeds only address 6800. The fib checks
compare 0 through 18 against an iterative recurrence with both base
values one.
