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

## Optional signed SSE2 replay

```sh
python3 -B product/max8.py --compare --sse2 --trace
```

Append `sse2` to the four comparison rows. Expect the same five answers
and a measured trace with 21 original instructions per call. The same
stream and start limits apply to `--stdin`. Without `--compare`,
`--sse2` appends the third tree to the untimed scalar pair. Omit
`--sse2` to keep the original order and row count.

Two unaligned loads read slots 0–3 and 4–7. Each stage uses signed
`pcmpgtd` and bitwise selection. After merging halves, `pshufd` with
0xb1 swaps adjacent lanes for the second stage. Then 0x4e exchanges
the two pairs for the third. Only lane zero is returned. The contract
is a value only, with no winner index on ties. In `metrics`,
`comparisons` counts the seven logical joins feeding that lane.
`vector_comparisons` counts three packed comparisons and
`lane_comparisons` counts all twelve lane comparisons.

With tracing, each call's `trace.lane_values` entry holds three vectors
of four signed results in low-to-high order. The first window gives
`[[6,7,8,3],[7,7,8,8],[8,8,8,8]]`. Three unaligned stores add 48 bytes
after the 21 offset records, totaling 216 bytes within the same 384-byte
limit. Check all twelve values against the original input subsets and
extract the seven postorder `join_values` for comparison to the pinned
tree. These are observations from an instrumented copy.

```sh
python3 -B product/max8.py --compare --sse2 --bench
```

Use the same six public profiles and output buffer described below.
The five-variant rotation includes the candidate. An additional
`bench.metrics.comparisons.existing` uses all available prior rows,
including balanced, as fixed alternatives. Each standalone Sloprove
total pays the full shared build and replay for the enabled trees.
The separate trace run is excluded from this timing experiment.

## One-command native timing replay

```sh
python3 -B product/max8.py --compare --bench
```

This emits the same four JSON lines with an added `bench` object.
Use only the public fixture in this mode. Combining it with `--stdin`
or `--trace`, or omitting `--compare`, exits 2 with no rows. A missing
compiler gives a skipped benchmark with null correctness and empty
metrics. A mismatch aborts the whole report. Check the exit code,
outer fixture and `bench.status == "measured"`, `bench.correct == true`
before reading any timings. Target, Python, Lean, compiler, flags,
function bytes and verification boundary come from the enclosing row.

### Inputs and timing

- [Versioned parameters](max8.json) fix one panel at 6,150 windows.
  Use `bench.stream` and each `bench.profiles[name].starts` in
  `profile_order`. Each profile begins at zero with 1,024 increments.
  Use constant strides 1 and 8, then alternate 1 and 8 every 1, 8,
  64 or 512 increments, starting with 1. Values at index i are
  `(37*i % 257)-128` through index 8199 except for the first 24.
  Those are eight signed minima, then −7 through −1 with −1 repeated,
  then four pairs of signed maximum and minimum. These inputs are public.
- The [common C caller](max8_bench.py) uses the reference assembler's
  compiler driver and flags. It calls each original checked function
  by pointer with just the current window address and stores one i32
  per return. The batch caller never consults a later start to select
  a kernel. Compare all ordered returns against independently sorted
  windows, including a single preflight pass and a discarded warmup
  round. Each profile's `results` records one pass after every copy
  matched. Outputs start as the bytewise complement of the oracle.
- Each timed sample covers 4,096 passes of one profile, 4,198,400
  calls. One reusable output buffer holds 16,793,600 bytes. Filling
  and checking it also use temporary copies of up to that size.
  `perf_counter_ns` brackets one Python-to-native call, including
  dispatch, indexing, the reductions and output stores. Preparation,
  poisoning and comparison fall outside this timer. No subtraction
  of an empty loop or per-call latency inference.
- For warmup round −1 and measured rounds 0 through 8, rotate
  `profile_order` left by the round number. For a profile at original
  zero-based index j rotate `variants` left by round plus j. All
  rotations wrap. Read raw `bench.metrics.samples_wall_ns` per profile,
  indexed by measured round. Sum six samples per variant into
  `round_wall_ns`, then take the median of nine sums. One round has
  25,190,400 calls per variant. Counts are fixed across hosts. Short
  samples, process layout, cache state and host noise can affect rank.

### Cost model

All times below are wall nanoseconds. Keep shared charges once per
experiment. The following totals estimate separate standalone runs.

- Outer `metrics.native_setup_wall_ns` includes tool queries, compile
  and link, inspection, loading, checked fixture calls and cleanup.
  `compile_link_wall_ns` is a subset. Shared panel setup includes caller
  build and load, inputs, oracle and buffer allocation. `setup_wall_ns`
  adds this shared setup, native setup and that variant's preflight.
  Each standalone tree also pays the entire shared Lean build and
  five-window VM replay. A standalone C baseline has no Lean dependency.
- `total_wall_ns` adds one median execution round to setup. This models
  a checked build followed by warm execution. `experiment_wall_ns`
  separately measures the whole comparison from fixture preparation
  through the last output check, including all variants, warmup and
  validation. Both exclude argument parsing and JSON publication.
- `comparisons.compiler` considers available GCC and Clang rows.
  `comparisons.fixed` also includes reference. Both choose one
  `fastest` by median execution and one `cheapest_total` by standalone
  total across the full mix. `total_delta_wall_ns` subtracts the latter.
  Against the fastest, let S be baseline minus candidate median execution
  and D be candidate minus baseline setup. For positive S,
  `break_even_panels` is `ceil(max(0,D) * 4096 / S)`.
  `experiment_break_even_panels` substitutes the entire experiment for
  candidate setup. Both return null for nonpositive S. These projections
  assume linear reuse at the observed batch rate. They do not establish
  a saving at smaller batch sizes or against every alternative at every
  horizon.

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
  the maximum in EAX. The emitters use caller-saved registers only.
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

[Specification](Max8Spec.lean) fixes the left fold, balanced tree and
the lane zero dependency tree.
[Implementation](Max8VM.lean) expresses a node as an AxiomLang conditional,
compiles it and runs its encoding at stack three and fuel six. Seven fresh
calls use 42 VM steps per window per tree. The 30-bit node is reusable.
[Proof](Max8Proof.lean) applies `AxiomVM.budget_runEncoded_correct` to the
two-input node, lifts it by tree induction and reassociates `Int.max`.
`Max8.both_exact` covers mathematical integers, hence also i32 inputs.
`Max8.sse2_exact` also permutes the leaves by commutativity to prove
the optional tree through the same encoded VM node. This theorem covers
the reduction order. Register contents, masks and shuffle immediates
are checked empirically.

The [Lean runner](Max8Run.lean) returns enabled trees and results.
The [host](max8.py) pins the tree shapes and compares each output to
Python's window maximum. The [scalar lowering](max8_native.py) evaluates
subtrees left first. Each join compares two 32-bit registers and selects
the right one when the left is signed-less. GNU objdump must recover
the intended operations and contiguous symbol bytes. Loaded bytes must
match. Each native return is checked against the same independent oracle.

Window extraction, JSON, assembly, machine code, toolchain, host loading,
instrumentation and costs remain empirical. No arbitrary VM-to-x86 translation, RV64 max
rewrite, general Wasm result, deployment or held-out score is supplied.
