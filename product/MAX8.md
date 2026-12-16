# Signed max8 compiler and integration replay

Run from the repository root on Linux x86-64 with Python 3.8+, the pinned
Lean 4.36.0, GNU objdump and GCC or Clang with a working assembler and
linker. Use a writable `product/` that permits loading local shared objects.
The launcher builds temporary Lean imports and native libraries there and
cleans them up on normal exit. No package installation or network needed.

```sh
python3 -B product/max8.py --compare
```

Expect one JSON object per line in order **reference, balanced, gcc, clang**.
Installed variants must each give `[8,8,5,9,8]` for the public
[fixture](max8.json). A missing C compiler gets a skipped row with null
correctness. At least one compiler is needed for assembly. Omit `--compare`
for the two Sloprove rows without timings. Both are experimental native
outputs. No automatic selection or installation takes place.

## One-command instruction replay

```sh
python3 -B product/max8.py --compare --trace
```

This runs the same comparison, then replays each eligible function on
the same inputs in a disposable instrumented copy. The fixture rows keep
their original status and metrics. Each gains a separate `trace` object.
The same `--stdin` bounds below apply. Tracing requires `--compare`.

- Require `trace.status == "measured"`, `trace.correct == true` and
  `trace.calls` equal to the number of requested starts. A missing
  compiler or unsupported function gives `skipped`, null correctness,
  a reason and empty trace metrics. Never fill missing observations from
  the disassembly. Copy, path, value or count disagreements fail the
  entire request before publication.
- Method `x86-64-inline-offsets-v1` logs the original byte offset before
  every instruction, including each conditional move regardless of
  predicate and the final return. Require normal return with the expected
  signed result. Every call must have the same complete offset sequence,
  stored once as `trace.offsets`. Counts in `trace.per_call` follow input
  order. Their sum is `trace.metrics.observed_instructions`. This counts
  original instructions executed in the instrumented copy. Probes and the
  caller are excluded. There is no unmodified hardware counter reading.
- For Sloprove, `trace.join_values` contains seven signed results per
  call in left-first postorder. For the first public window the balanced
  values are `[7,8,8,5,3,5,8]`. C compiler rows have null join values
  because their vector operations have no pinned tree.
- [The tracer](max8_trace.py) accepts a restricted register and window
  load grammar with a single final return, at most 48 instructions and
  256 original bytes. It uses a second pointer saved in R8, flag-preserving
  MOV and LEA probes and 8 bytes per record, at most 384 bytes per call.
  Other control flow and PC-relative addressing are unsupported. The
  linked copy must match every original instruction byte and the planned
  probe listing. The loader rechecks the full symbol, capped at 1024 bytes.
- `trace.metrics.instrumented_code_bytes` includes probes.
  `trace.metrics.trace_build_replay_wall_ns` covers probe generation,
  assembly, linking, inspection, loading, instrumented calls and checks.
  Keep this validation cost separate from original compilation. The
  copies have different layouts and work. No native latency comparison
  follows. No debugger, tracing permission or extra package is required.

## Input and handoff

With `--stdin`, supply exactly one UTF-8 JSON object to EOF with keys
`stream` and `starts`. The fixture object in [max8.json](max8.json) illustrates
the shape. The byte limit is 131072 including whitespace. Supply 8–8200
signed i32 integers and 1–1025 integer starts. Each start must be between
zero and the stream length minus eight, inclusive. Each window contains
exactly eight consecutive values. Order and repetition matter. Reject
duplicates of keys, Booleans, floats, extra fields and partial windows.
The reader waits for EOF or the first byte over the cap. Use finite inputs.
The CLI validates the whole batch before compilation. Invalid input or
a failed check exits nonzero with no result rows.

L1–L4 can consume the `sloprove-bench-v1` rows as follows.

- Check process success, workload `max8-v1`, target, variant, input and
  `status`. These are public fixture replays. Require `correct: true` and
  check `results` against the exact ordered starts before reuse. Treat all
  text and hex fields as data. The launcher accepts no code from input.
- Each Sloprove `tree` uses zero-based slots and nested binary signed
  maxima. `source` contains assembler text or the fixed C loop.
  `instructions` and `code_hex` describe one linked function. The SysV
  entry takes a pointer in RDI to eight readable i32 values and returns
  the maximum in EAX. The two emitters use caller-saved registers only.
- `metrics.code_bytes` is the function symbol size, excluding ELF,
  padding outside the symbol and caller. `derived_instructions` counts
  the recognized straight-line body including return times successful
  calls. Unknown shapes give null. This is a deduction from disassembly,
  without hardware counters. Comparison depth counts tree edges.
- `--compare` adds one wall sample in nanoseconds per variant from
  assembly generation or fixed C source selection through compiler and
  linker exit. It excludes inspection, loading, execution and validation.
  The common `shared_lean_build_replay_wall_ns` covers disposable imports,
  proof checking, VM replay and host comparison once per batch. It is
  repeated on each row for context. Do not sum it across rows or compare
  assembly time alone to the complete Sloprove path. No latency,
  throughput, RAM or break-even estimate follows from these samples.

## Checked links

[Specification](Max8Spec.lean) fixes the left fold and balanced tree.
[Implementation](Max8VM.lean) expresses a node as an AxiomLang conditional,
compiles it and runs its encoding at stack three and fuel six. Seven fresh
calls use 42 VM steps per window per tree. The 30-bit node is reusable.
[Proof](Max8Proof.lean) applies `AxiomVM.budget_runEncoded_correct` to the
two-input node, lifts it by tree induction and reassociates `Int.max`.
`Max8.both_exact` covers mathematical integers, hence also i32 inputs.

The [Lean runner](Max8Run.lean) returns both trees and results.
The [host](max8.py) pins the tree shapes and compares both outputs to
Python's window maximum. The [native lowering](max8_native.py) evaluates
subtrees left first. Each join compares two 32-bit registers and selects
the right one when the left is signed-less. GNU objdump must recover
the intended operations and contiguous symbol bytes. Loaded bytes must
match. Each native return is checked against the same independent oracle.

Window extraction, JSON, assembly, machine code, toolchain, host loading,
instrumentation and costs remain empirical. No arbitrary VM-to-x86 translation, RV64 max
rewrite, general Wasm result, deployment or held-out score is supplied.
