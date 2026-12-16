# Recheck optimized Watris pairs and unsigned reports with pinned Lean

2026-12-16 · [CLI](sloprove.py) · [Quickstart](README.md#v01-wasm-size-pass)
· [Format and limits](WASM.md#recheck-an-optimized-pair) · [Tests](wasm_smoke.py)

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md)
and published handoffs. Independently checked these two primary sources.

- [in-toto Statement v1](https://github.com/in-toto/attestation/blob/main/spec/v1/statement.md)
  requires a digest per subject and a separate `predicateType`. Digest
  matching alone ignores content type. Keep distinct input and output
  roles and compare the schema, pass and exact proof revision as well as
  both hashes. This local format makes no in-toto authentication claim.
- [Python 3.13 JSON decoder](https://docs.python.org/3.13/library/json.html#repeated-names-within-an-object)
  keeps the last duplicate by default. `object_pairs_hook` exposes every
  object's pairs before that loss. Reject duplicate decoded names even in
  nested evidence. This resolves parsing ambiguity but says nothing about
  which artifacts a row describes.

`verify-report` reconstructs the entire v1 row from the supplied pair
under a new caller assertion of `--fresh-zero`. It refuses unchanged
copies and requires fresh Node checks, exact proposal equality and a new
pinned Lean run. Trusting `checks.lean.accepted` or just the two hashes
would let a rewritten row vouch for changed bytes. The 8,192-byte UTF-8
cap allows reformatting the observed 1,927-byte report. Extra fields and
boolean/integer substitutions fail. Lean still needs temporary build
space under product and has a shared 60-second budget.

All 13 supplied checksum entries matched. `python3 -B product/smoke.py`
exited 0 with the pinned fixtures and closure. In an environment without
either, `python3 -B product/wasm_smoke.py` exited 0, requiring refusal
without a checker and skipping the optional upstream checks. The
[quickstart](README.md)
accepted **2,987 → 2,708 bytes**, saving 279. Both output hashes were
updated after flipping retained byte 2402. Node validated the edit and
the structural comparison rejected it. A stale revision, repeated
`fresh_zero`, missing host assertion, missing Lean executable and missing
sources also failed. Reordered synthetic evidence passed. File contents,
inodes, modification times and scratch directory entries were unchanged
after rechecks. The pinned replay matched 4,096 updates, detected dirty
memory and passed 63 LLVM checks. Binaryen 119 at 2,699 bytes still wins
by nine bytes. No speed inference.

The reviewed closure remains pinned to the snapshot labeled
`a86b4196aee71486a633df3231eefb68f76b4834`. The theorem covers fixed
reconstruction and modeled initialization. It excludes caller freshness,
artifact provenance, report parsing, CLI behavior and general Wasm.
**Research handoff** — for the reported `ab6bb3bb` data-vector decoder,
publish revision-bound source digests and show how `plans?` connects
both framed vectors to the initialization theorem. The current gate
does not depend on that handoff.

## Earlier Lean acceptance before writing optimized Watris modules

2026-12-16 · [CLI](sloprove.py) · [Source pins](watris_gate.py) ·
[Lean wrapper](WatrisGate.lean) · [Contract and reproduction](WASM.md) ·
[Controls](wasm_smoke.py)

Reviewed the preliminary comparison, the local research notes and the
published handoffs. Independently checked both primary sources before editing.

- [Lean, Running a Program](https://lean-lang.org/functional_programming_in_lean/Hello___-World___/Running-a-Program/)
  describes how `lean --run` invokes `main`. An `IO Unit` action can print
  either verdict and finish normally. Require exit zero and the exact
  positive response with revision, contract and both complete byte strings.
- [WebAssembly Core 3.0, Binary Modules](https://webassembly.github.io/spec/core/binary/modules.html)
  (2026-12-11, Data Count Section and Modules) requires section 12 for
  any data index in code. Validation plus rejecting that section excludes
  those consumers. This grammar supplies a fact the fixed-layout Lean
  proposal takes as evidence. It cannot establish fresh imported memory
  or equality of initialization. Keep the explicit host promise.

The CLI rebuilds ten SHA-256-pinned modules with Lean 4.36.0 and checks
`Watris.propose` before reserving either destination. It rejects precomputed
verdicts as a substitute for comparing the pair. Validation, replay, a known
digest or a vote alone cannot authorize a change. A byte-identical copy
has no Lean receipt. The [interchange](WASM.md#output-and-interchange)
binds both hashes, the contract, checker, toolchain and source closure.

The reviewed snapshot is attributed to research
`a86b4196aee71486a633df3231eefb68f76b4834`. Eight modules matched this
tree. The two WasmZero sources were reviewed locally. The Git object was
unavailable here, so the revision attribution remains independently
unconfirmed. Closure SHA-256 in import order
`37ce47a33763abcf5addd4f9652a399f0039a32b6453245e3f7d6548e37b04e8`.
No sibling sources or compiled objects are distributed in this lane.

### Results and limits

All 13 local checksum entries matched. The real CLI with `--fresh-zero`
produced **2,987 → 2,708 bytes**, saving 279 (9.34%). The result matched
the [pilot pin](wasm_fixtures.json) byte for byte. Binaryen 119 with
the same host promise still won by nine bytes. The ordinary Oz input
(2,980 bytes) produced a valid 2,701-byte Python proposal outside the proof
layout. The CLI refused it. No speed conclusion.

`python3 -B product/wasm_smoke.py` and `python3 -B product/smoke.py`
both exited 0 with the snapshot and fixtures. The documented invocation
returned the same JSON on stdout and disk.
A synthetic module with different retained bytes also passed. Changing
one retained byte only in the candidate passed Node validation and failed
Lean. Missing checker or executable, wrong Lean revision, unavailable or
altered sources, missing host promise, missing or mismatched evidence
and a simulated timeout left both destinations
absent. The fixture-absent run also passed, including refusal with no proof
closure. The pinned replay matched full pages and ordered calls for 4,096
updates. The dirty-byte control diverged. All 63 LLVM checks passed.

`propose_sound` covers fixed-layout reconstruction and a common successful
modeled initialization result. The Lean phase has a 60-second budget.
The theorem excludes
CLI behavior, parsing, host state, general Wasm, deployed behavior or
performance. **Research handoff** — publish revision-authenticated source
digests for the reported framing work at `0e06ba18` and a theorem joining
frame verification, memory and data-consumer facts with initialization.
Please extend the witness to the 2,980 → 2,701 ordinary Oz pair before
that proposal becomes writable.

## Earlier Watris size pass

2026-12-16 · [Pass](wasm_size.py) · [Pinned replay](wasm_replay.mjs) ·
[Rebuild](WASM.md#rebuild-the-comparison)

[Binaryen MemoryPacking](https://raw.githubusercontent.com/WebAssembly/binaryen/main/src/passes/MemoryPacking.cpp)
and [Core memory.init](https://webassembly.github.io/spec/core/exec/instructions.html)
motivated minimum-memory bounds and rejecting earlier intersections with
the omitted interval. The first pass removed the final record at [6800,
7072), saving 272 payload and seven framing bytes. Its validation-only
write policy is superseded above. All seven Wasm digests were reproduced.
The original replay saw 180,382 calls and state changes on 4,067 updates.
The LLVM O2, Oz and Binaryen-on-O2 copies stayed at 184, 164 and 176 bytes.

## Earlier optional signed SSE2 Max8 reduction

2026-12-16 · [Replay and limits](MAX8.md#optional-signed-sse2-replay)
· [Contract](max8.json) · [Proof](Max8Proof.lean)

**Shared L0 result.** All five variants returned **[8,8,5,9,8]** at
[0,1,3,11,12] on public max8-v1. All ordered outputs matched on the
six frozen profiles. Clang ran fastest in both timing runs. SSE2 took
3.632 / 3.802 ms longer per round and both break-even projections were
null. GCC had the lowest standalone total in both runs. Keep SSE2
opt-in and the four default comparison rows unchanged.

Reviewed the preliminary SSE2 comparison, [local research](../spec/RecompileResearch.md)
and published handoffs. Independently checked both sources before editing.

- [Clang emmintrin.h](https://clang.llvm.org/doxygen/emmintrin_8h.html)
  specifies four signed comparisons with zero or all-one masks for
  `_mm_cmpgt_epi32`. `_mm_andnot_si128` complements the first operand.
  Keep the mask as the destination of PANDN. The low two bits of
  `_mm_shuffle_epi32` choose lane zero. Use 0xb1 then 0x4e and inspect
  all lanes because the API cannot validate our register assignments.
- [GCC 15.1 §3.20.54](https://gcc.gnu.org/onlinedocs/gcc-15.1.0/gcc/x86-Options.html)
  includes SSE2 in `-march=x86-64` and distinguishes ISA selection from
  tuning. This sets a common target, with no prediction of instruction
  choice or speed. Reject SSE4.1 PMAXSD and host-specific tuning here.

### Five-way comparison

Linux x86-64 SysV, Xeon E5-2683 v4, Python 3.14.4, Lean 4.36.0,
GNU objdump 2.46, GCC 15.2.0 for assembly, caller and GCC C, Clang
23.1.1 for Clang C. Same [flags](max8_native.py), public 8,200-value
stream and six start sequences as the previous timing replay.
`python3 -B product/max8.py --compare --sse2 --bench` ran twice.
Times are **A / B in wall milliseconds**. Compile and link is part
of setup. Execution is the median of nine rounds of 4,096 × 6,150
calls after warmup. Total adds setup to that median.

| Variant | Function bytes | Instructions per call | Compile and link | Setup | Execution | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Reference | 59 | 23 | 13.184 / 13.652 | 10270.968 / 10234.142 | 79.304 / 82.958 | 10350.273 / 10317.100 |
| Balanced | 59 | 23 | 12.985 / 12.275 | 10268.705 / 10232.827 | 79.143 / 82.690 | 10347.847 / 10315.517 |
| GCC | 121 | 33 | 35.342 / 38.232 | 152.433 / 134.701 | 99.312 / 103.566 | 251.745 / 238.267 |
| Clang | 73 | 19 | 51.811 / 72.454 | 184.339 / 191.273 | 72.479 / 75.571 | 256.817 / 266.845 |
| SSE2 | 84 | 21 | 13.332 / 13.438 | 10268.745 / 10232.990 | 76.111 / 79.374 | 10344.856 / 10312.363 |

Shared Lean build, proof checking and five-window VM replay took
10138.576 / 10122.657 ms, charged fully to each standalone Sloprove
tree. Caller and panel setup took 105.252 / 83.845 ms. Whole experiments
including validation and losing variants took 16688.918 / 16952.665 ms.
The new `comparisons.existing` includes balanced among fixed alternatives.

`python3 -B product/max8.py --compare --sse2 --trace` observed 105
original SSE2 instructions on five calls. Its separate trace build and
replay took 15.653 ms. A separate native replay of each profile through
`max8_bench.panel`, `max8_native.native` with tracing and
`smoke.check_max8_trace` observed 141450, 141450, 202950, 116850 and
129150 original instructions respectively over 6,150 calls per variant.
The SSE2 copy logged 73,800 lane values. Counts exclude probes and
caller. The timings above use uninstrumented functions.

`python3 -B product/smoke.py` exited 0 with ten passing groups after
three stream descriptor warnings. The 1,025-window trace included all
256 assignments of i32 endpoints, every single winning lane, cross-half
ties and all-negative windows. Invalid starts after valid ones produced
no rows. A substituted tree failed replay. Replacing shuffle 0xb1 by
0xe4 preserved the first answer 8 but failed the intermediate lane check.
`python3 -B product/max8.py --sse2` also passed with three untimed rows.

`Max8.sse2_exact` proves the permuted tree of encoded VM nodes equals
the integer reference. Native mask selection, shuffle execution, CLI,
trace and timing remain empirical. No winner index, holdout, program or
game score, p99, RAM or deployment result. Full gate and independent
supervisor review remain pending.

**Handoff.** Published Runtime evidence tracks rightmost winners across
edits. L1 should keep its index check separate when comparing value-only
results on these starts. Research should prove signed 32-bit mask
selection and the two packed permutations against this lane-zero tree
before any native adoption. No sibling implementation imported.

## Earlier native Max8 batches and break even against fixed compilers

2026-12-16 · [One-command replay](MAX8.md#one-command-native-timing-replay)
· [Panel limits](max8.json) · [Batch and cost model](max8_bench.py)

**Shared L0 result.** All four variants returned **[8,8,5,9,8]** on
max8-v1 at starts [0,1,3,11,12]. All ordered results matched across
six public profiles. Clang had the lowest median execution time in both
recorded runs. Neither tree had positive savings against Clang, so both
break-even estimates were null. With setup included, GCC led by 7.399 ms
in run A and Clang led by 1.218 ms in run B. No stable total-cost winner
or automatic replacement follows.

Reviewed the preliminary comparison and published handoffs. Independently
checked both primary sources before editing.

- [Google Benchmark user guide, timing and repetitions](https://github.com/google/benchmark/blob/main/docs/user_guide.md#timing-and-repetition-control)
  discards measurements during `MinWarmUpTime` and offers
  `--benchmark_enable_random_interleaving` to reduce bias from changing
  system state. Rotate both profiles and variants deterministically to
  reproduce order. Discard one complete warmup round. This cannot remove
  scheduling noise.
- [pyperf 2.11.0 Runner CLI, loop iterations](https://pyperf.readthedocs.io/en/stable/runner.html#loop-iterations)
  calibrates to 100 ms per raw value by default and normally uses 20
  CPython processes with one ignored warmup each. Its
  [worker procedure](https://pyperf.readthedocs.io/en/stable/run_benchmark.html#pyperf-architecture)
  separates calibration from sampling. Use fixed equal work in one process
  to bound output storage and keep the checked mappings. Our shorter
  samples lack that calibration and independent process coverage.

Chose a common native batch caller with a separate ordered output check
over timing Python calls per window or ranking by instrumented counts.
The same mapped functions used in fixture replay take one current window
each. The timer includes indirect dispatch and output stores. Every pass,
including warmup, must match sorted windows after filling the buffer with
the complement of each expected result. The panel replaces the previous
trace stream's first 24 values with extremes and negative ties. Ordered
profile sums were 27917398381, 112835, 6442563478, 111898, 27917398332
and 27917398346 for strides 1, 8 and alternating blocks 1, 8, 64, 512.

### Two local runs of `python3 -B product/max8.py --compare --bench`

Linux x86-64 SysV, Xeon E5-2683 v4, Python 3.14.4, Lean 4.36.0,
GNU objdump 2.46, GCC 15.2.0 for both trees, caller and GCC C,
Clang 23.1.1 for Clang C. Same generic x86-64 flags as the trace
below. All cells give **A / B in wall milliseconds**. Execution is the
median of nine round sums, each covering 4,096 × 6,150 calls. Compile
and link is part of setup. Total models standalone setup plus execution.

| Variant | Compile and link | Setup | Execution | Total |
| --- | ---: | ---: | ---: | ---: |
| Reference | 12.577 / 12.007 | 10634.486 / 10209.422 | 94.150 / 83.795 | 10728.636 / 10293.217 |
| Balanced | 11.699 / 10.988 | 10631.479 / 10205.938 | 85.711 / 83.511 | 10717.190 / 10289.449 |
| GCC | 34.074 / 33.952 | 149.474 / 150.025 | 108.998 / 105.049 | 258.472 / 255.073 |
| Clang | 58.261 / 50.600 | 188.838 / 178.595 | 77.034 / 75.260 | 265.871 / 253.855 |

Shared Lean build, proof checking and fixture replay cost 10503.965 /
10078.788 ms once, charged in full to either standalone tree. Shared
caller and panel setup cost 105.124 / 104.482 ms. Entire experiments
through validation, including losing variants, took 16469.720 /
15639.553 ms. Raw samples and per-profile outputs are in the emitted
JSON. No holdout, application score, RAM measurement or p99 inference.

`python3 -B product/smoke.py` exited 0 with ten passing groups.
Three stream descriptor warnings appeared before the passes. New checks
recomputed every profile, round and comparison, exercised positive, zero
and negative savings, rejected swapped or missing earlier results and
an undersized buffer, and confirmed three invalid option combinations
produced no rows. Existing invalid ranges and proof replay tests passed.
Separate one-pass host controls masked each C compiler in turn. Each
absent row was skipped with null correctness and empty benchmark metrics,
and only the installed compiler entered the compiler comparison.
Lean covers the two trees through AxiomVM. The caller, native functions,
input handling, timing and extrapolation remain empirical. Supervisor
verification and the full upstream gate remain pending.

Published L1 evidence reports full recomputation winning on a separate
mutable RV64 panel. L1 should replay these exact ordered host starts
and values against one fixed Clang loop, charging cache checks,
invalidation and fallback. Keep mutable/RV64 results separate. No
sibling code imported. The earlier signed native node proof request
still applies before adoption.

## Earlier native instruction trace and tree joins

2026-12-16 · [Compiler replay](MAX8.md) · [Limits](max8.json)

**Shared L0 result.** `python3 -B product/max8.py --compare --trace`
returned **[8,8,5,9,8]** on public max8-v1 starts 0, 1, 3, 11, 12
for all four variants. Both Sloprove trees tied on size and instructions.
Clang used 14 more bytes and executed 20 fewer original instructions
across five instrumented calls. The 70 intermediate signed tree results
also matched. The first balanced window gave 7, 8, 8, 5, 3, 5, 8.

Reviewed the preliminary GDB and Callgrind comparison, supplied runtime
and research notes and [local research](../spec/RecompileResearch.md).
Independently checked these primary sources before editing.

- [Intel Pin 4.1, Simple Instruction Count and Instruction Address Trace](https://software.intel.com/sites/landingpage/pintool/docs/99687/Pin/doc/html/index.html)
  places `INS_InsertCall` at `IPOINT_BEFORE`. The address example uses
  `IARG_INST_PTR`. Its separate predicated API can omit a false CMOV.
  Use unconditional probes and original byte offsets so each CMOV counts
  once. Our local emitter logs constants at checked sites, without Pin.
- [GNU GDB instruction stepping](https://sourceware.org/gdb/current/onlinedocs/gdb.html/GDB_002fMI-Program-Execution.html)
  resumes for one instruction with `-exec-step-instruction`.
  [StopEvent.details](https://sourceware.org/gdb/current/onlinedocs/gdb.html/Events-In-Python.html)
  exposes the stop reason. This could observe the original layout.
  GDB 17.1 could not start a test inferior here because ptrace was
  denied. No debugger measurement was made.
- [Callgrind §6.2.2](https://valgrind.org/docs/manual/cl-manual.html)
  toggles collection on function entry and exit with
  `--toggle-collect=function`. Aggregate instruction reads alone would
  miss a corrupt intermediate result hidden by a later maximum.
  Valgrind was absent. Chose local probes over a new dependency.

### Public fixture measurements

Linux x86-64 SysV, Python 3.14.4, Lean 4.36.0, GNU objdump 2.46,
GCC 15.2.0 for both trees and GCC C, Clang 23.1.1 for Clang C.
Both C baselines use the same loop with `-O3 -march=x86-64 -mtune=generic`.
Original and instrumented bytes are function sizes. Counts include RET
and exclude probes and caller. One wall sample per phase, in milliseconds.

| Variant | Original bytes | Instrumented bytes | Derived / observed over 5 calls | Original compile and link ms | Trace build and replay ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reference | 59 | 339 | 115 / 115 | 14.104 | 16.553 |
| Balanced | 59 | 339 | 115 / 115 | 11.073 | 17.595 |
| GCC | 121 | 483 | 165 / 165 | 34.255 | 17.394 |
| Clang | 73 | 281 | 95 / 95 | 49.576 | 42.702 |

Shared Lean build, proof check and replay took 9.928 s once. Original
compilation excludes inspection and execution. Trace time includes its
own assembly, linking, inspection, loading, replay and checks. The
[tracer](max8_trace.py) checks the copied bytes and probe listing against
the original disassembly, then compares every logged path and return.
This shares instruction boundaries with the derived count. Probe overhead
and changed layout preclude an uninstrumented latency or retirement claim.

### Replay, refusals and handoff

`python3 -B product/smoke.py` exited 0 with all ten groups passing.
The original and traced 8200-sample, 1025-start batches covered all
256 endpoint assignments, negative ties, unique winners, duplicates
and reordered starts. The trace checks rejected an incomplete copy,
a changed byte, a missing return marker, a repeated offset, a wrong
return and a stale intermediate maximum despite the correct final
result. Invalid ranges and standalone `--trace` produced no rows.
Unsupported control flow, memory forms, oversized functions and a
missing compiler were exercised without publishing trace measurements.

Six public `--stdin --compare --trace` batches used sample i equal to
`(37*i % 257)-128`, length 8200, start zero and 1024 increments.
Fixed strides 1 and 8, then alternating blocks of 1, 8, 64 and 512
increments starting with stride 1 gave sums 113222, 113125, 113121,
112878, 113173 and 113187. Every result matched a sorted window.
Each 1025-call batch logged **23575 / 23575 / 33825 / 19475** original
instructions in table order. Each call consumes only its current window.
These are public checks. No holdout, external program, game, end-to-end
speed, RAM, p99 or break-even result.

The published L1 rightmost-winner rule motivates a follow-up. L1 should
replay duplicate maxima leaving a frame and compare every retained or
retried publication against the fixed ordered results. Charge lookup,
invalidation and retry against a fixed implementation on the same
target. Keep RV64 costs separate from x86-64 counts. No sibling checkout
was integrated. Research should prove signed CMP and CMOVL implement
the binary node with explicit flag, register and memory assumptions
before native adoption. No change to Lean coverage, verification
policy or budgets. Full verification remains with the supervisor.

## Earlier Max8 compiler and VM replay

2026-12-16 · [LLVM llvm.smax](https://llvm.org/docs/LangRef.html#llvm-smax-intrinsic)
specifies signed pairwise selection. [GCC x86 options](https://gcc.gnu.org/onlinedocs/gcc/x86-Options.html)
separate ISA and tuning. Fixed generic x86-64 and seven binary joins.
`python3 -B product/max8.py --compare` gave the same public outputs,
original sizes and derived counts as above. Tree depth fell from seven
to three. The earlier single compile and link samples were 13.994,
10.981, 30.580 and 60.283 ms in table order plus one shared 10.348 s
Lean build and replay. Untimed tree bytes matched. Ten smoke groups
passed with three descriptor warnings. Tests refused 17 invalid inputs,
tree and Boolean substitutions and an unsigned CMOV mutation.

[Max8.both_exact](Max8Proof.lean) proves equivalence to the fixed left
fold for all integer windows via seven fresh [encoded VM](Max8VM.lean)
calls per tree, 30 bits per node, fuel six, stack three. The local
`#print axioms` check listed propext, Classical.choice and Quot.sound.
Python checks tree identity, results, operations and linked and loaded
bytes. No proof covers extraction, CLI, x86 lowering, instrumentation,
tools, costs or deployment. The constant threshold rewrite does not
apply to two variable inputs.

## Earlier compact AxiomLang rolling alert replay

2026-12-16 · Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md) and supplied lane evidence.
Independently checked both primary sources before editing.

- [Python 3.14.11 itertools recipes](https://docs.python.org/3.14/library/itertools.html#itertools-recipes)
  primes a bounded deque with n−1 items in `sliding_window` and emits
  after each append. Seven inputs give five full triples. Use that
  membership rule to check all five eight-sample windows on 12 inputs,
  even when the caller selects only three. The recipe specifies no retry.
- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  permits a null result from `minvfunc` to force a full recount of the
  current frame. Removing 10²⁰ from a floating sum can leave zero when
  one is required. Use exact integer contributions and retry on the
  original pair at the same start. PostgreSQL addresses state inversion
  while Python defines membership. Neither establishes safe publication
  or RV64 equivalence.

### One compact source through window publication

[Run the example](os/APP.md#create-and-replay-a-rolling-alert-app).
`predicate-roll` keeps the 18-byte p1 reader and [os1 plan](os/os1.json).
The caller pins signed i32 COUNT_LT 7, width eight, starts and lifecycle.
Rejected adding scheduling or recovery fields to model output. A pure
predicate cannot authorize a change to either. [Lean](os/Stream.lean)
now returns both regenerated source and full counts from one invocation.
It checks `AxiomLang.infer`, Mask and VM execution, then the fresh dead-a1
pair `930570003325b500` at fuel 2 and `RV64.recompile` result `13257500`
at fuel 1. The host rechecks the exact artifacts, traces and all counts
around preview. The preview shows signed `x < 7`, Bool, effects `[]`
and starts 0, 2, 4. Full counts were [2, 1, 0, 1, 2].

`python3 -B product/smoke.py` passed all nine groups with Python 3.14.4
and Lean 4.36.0. Three standalone launches matched the preview and
[ledger](os/ROLL.md#execution-and-costs). Fixed columns use compact
blocks. All six fixed trials face the same faults as the selected row.

| Trial | Exit | Counts | Attempts | Block steps | Units | Direct | Adjacent | Stride two |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Admitted | 0 | [2, 0, 2] | 3 | 64 | 171 | 184 | 190 | 166 |
| Veto 2 | 1 | [2, 0, 2] | 4 | 96 | 237 | 251 | 256 | 232 |
| Veto 2 and failed retry | 2 | [2, 0] | 4 | 96 | 236 | 250 | 255 | 231 |

**Fixed stride two won by five modeled units each time.** The difference
was one offer check, three lifecycle actions and one lookahead. The last
row charges two admissions, three lifecycle actions, three dispatches,
four lookups, one decision, three probes, two stores, 56 loads, 96 block
steps, 56 arithmetic operations, four checks, two recoveries, two commits
and two yields. The shorter prefix precludes a full-run gain comparison.

Both faults at start 4 changed 2 to 3 privately. Only the first two
windows survived, with a cleared slot and null plan. [Smoke](smoke.py)
swept ordinals 0–2 for single and double faults. Missing, stale, malformed,
oversized, unsupported and wrong-cut offers never activated the slot.
Cut 8 failed even when its count matched. Changing preview starts or an
unrequested count's type stopped replay. A clean rerun matched. At 64
alternating i32 extrema the final failed retry retained 56 counts of four
in 58 attempts. Fixed original direct reached 1,856 modeled block steps.

The two blocks total 12 bytes. Packed inputs need at most 256 sample
bytes and 57 starts. One reusable start and count last only within a
trial. Host construction, alternative search and diagnostics are outside
the model. No guest image, RAM, time, model, token or monetary measurements.
The block proof excludes CLI, policy, rolling arithmetic, effects isolation,
publication and recovery. Full verification is external.

Runtime should independently bind the linked blocks and caller policy,
replay this [fixture](os/os1.json) at fresh entries and check that a
failed second attempt leaves two publications and the last completed
scores unchanged. Compare against fixed stride two including recovery.
The supplied runtime report motivates this check. No sibling code,
persistent resume, guest transport or deployment is included.

## Earlier predicate retry at one sample

2026-12-16 · [SQLite testing](https://www.sqlite.org/testing.html)
and [Linux fault injection](https://docs.kernel.org/6.12/fault-injection/fault-injection.html)
informed the [per-sample prefix checks](os/APP.md#check-the-committed-prefix).
Six positions passed. Veto 3 and failed retry retained `111` with a null
plan after five attempts. Admitted, veto and terminal costs were 48, 54
and 40 versus 37, 46 and 32 fixed compact. At 64 samples and cut −64
the last failed retry retained 63 bits and 32 alerts in 65 attempts.

## Earlier exact artifact and review checks

2026-12-15 · [Python 3.14](https://docs.python.org/3.14/builtins/stdtypes.html#boolean-type-bool)
allows Boolean and integer equality. [python-jsonschema 4.25.0](https://python-jsonschema.readthedocs.io/en/v4.25.0/_modules/jsonschema/_types/)
excludes Booleans but its Draft 6 integer check accepts integral floats.
Use exact recursive [p1 checks](os/predicate.py). Three prior host
substitutions reached activation. Boolean compact fuel and a float trace
bit now give `inconsistent_reference`. Boolean preview fuel and integer
eligibility give `inconsistent_review`. All four exited 2 before scheduling
and fresh Lean replays matched the clean run. All eight groups passed.

## Earlier open writer and recovery

2026-12-15 · [Python poll.poll](https://docs.python.org/3.14/library/select.html#select.poll.poll)
uses milliseconds. [Linux poll(2)](https://man7.org/linux/man-pages/man2/poll.2.html)
allows queued bytes on hangup. [pipe(7)](https://man7.org/linux/man-pages/man7/pipe.7.html)
distinguishes EAGAIN from EOF. Keep one 1000 ms deadline for 18 bytes
through EOF, probe byte 19 and restore blocking mode. This bounds intake
waits only. An open writer previously blocked at 1.5 s. The updated
probe timed out at 1.0051 s. Two fragments passed at 300 ms. A trailing
byte, slow fragments and EOF at expiry failed. Timeout gave exit 1,
zero activations and checked FIXED batch 1 at 38 modeled units excluding
host wait. Missing Lean gave exit 2 with no preview or plan.

## Earlier compact AxiomLang alert replay

2026-12-15 · [CEL](https://cel.dev/overview/cel-overview) separates
environment checking from evaluation. [Wasmtime deserialization](https://docs.wasmtime.dev/api/wasmtime/struct.Module.html#method.deserialize)
requires trusted artifact provenance. Pin Int slot zero, Bool result
and empty effects, regenerate both blocks locally and check them before
and after preview. The 15-byte `p1:00000001:x<7` uses `AxiomLang.infer`,
a recovered Mask, 39 VM bits, stack 3 and fuel 6. The pair
`930570003325b500` at fuel 2 became `13257500` at fuel 1. Veto 3 took
seven attempts, six commits and ten block instructions. A cutoff of 8
matched a stream missing 7 but failed intent at witness 7. Stale,
malformed, oversized, block, trace, fuel and preview changes failed.
Cut −64 reached 96 VM bits, 64 samples and 65 attempts. Canonical
research framing vectors remain pending.

GNU time observed the [launcher example](os/APP.md) and variants once
each, including local imports, checking, comparisons and output.

| Case | Exit | Trial units | Best fixed units | Host seconds | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| No offer | 0 | 37 | 37 | 12.70 | 665296 |
| Exact | 0 | 48 | 37 | 12.69 | 668996 |
| Veto 3 | 1 | 54 | 46 | 12.56 | 646260 |
| Cut 8 | 1 | 38 | 37 | 12.65 | 656752 |

An invalid veto at 6 exited 2 without a preview or plan. **Fixed compact
won against the proposal.** One extra admission, four lifecycle events
and six polls cost eleven [modeled units](os/APP.md#reading-costs).
Both trials charge dispatch, lookup, checks, commits and yields. Five
later compact dispatches reused the checked result on the clean run.
The 12 block bytes exclude image and RAM overhead. No guest or timing
advantage established. This was synthetic input with no model, token,
retry-cost or monetary measurement.

## Earlier changing FAIR 2 work

2026-12-15 · [PostgreSQL 18 PREPARE](https://www.postgresql.org/docs/18/sql-prepare.html)
charges replanning across executions. [SQLite statement counters](https://www.sqlite.org/c3ref/c_stmtstatus_counter.html)
separate runs, work and memory. The [session](os/FAIR_ROLL.md#learn-across-two-phases)
kept one preference per job, clearing windows each invocation. All seven
prior groups passed. Two four-invocation phases published 144 counts.
Learning beat the 8,768-unit direct default at 8,267 but lost every prefix
to fixed service, ending 347 above 7,920. Final A:8 veto cost 8,339 versus
7,992. The maximum reached 912 publications, 913 attempts and 29,216
block steps. Guest measurements and lifecycle proof remain open.

## Earlier mixed stride FAIR 2 replay

2026-12-15 · [Kafka Streams](https://kafka.apache.org/documentation/streams/architecture/)
motivated independent state and [SQLite window callbacks](https://www.sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
informed private subtraction and addition. The staged sample gave A
2, 0, 2 and B 2, 1, 1 at 382 versus 329 fixed. All six vetoes recovered.
A:2 retried at tick 5 at 448 versus 413. Continuous service cost 339,
direct 369. Uneven work cost 595 versus 569 fixed, with direct A and
stride2 B saving 13 over uniform. The maximum trial reached 114
publications, 115 attempts and 3,680 block steps. Earlier launches took
12.22–12.58 seconds. Same-tick resets cleared both caches.

## Earlier stride two replay

2026-12-15 · [pandas 2.2.3 roll_sum](https://raw.githubusercontent.com/pandas-dev/pandas/v2.2.3/pandas/_libs/window/aggregations.pyx)
updates both changed ranges. [PostgreSQL window executor](https://doxygen.postgresql.org/nodeWindowAgg_8c_source.html#l00815)
restarts on failed inverse. [Single ROLL 8](os/ROLL.md) at starts
0, 2, 4 returned 2, 0, 2 with 8, 4, 4 calls. All three vetoes recovered.
Enabled cost 171 against 166 fixed, or 237 against 232 with veto 2.
Six windows with zero, one and two stride-two edges cost fixed stride2
379, 367 and 355 versus direct 367. Selected cost 383, 372 and 360.
The earlier host examples took 12.25–12.58 seconds. Trial bounds were
58 attempts and 1,856 modeled block steps. Guest crossover remains open.

## Earlier adjacent windows

2026-12-15 · [PostgreSQL 18 moving aggregates](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
requires exact removal or restart. [SQLite window callbacks](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
separate observation from mutation. The staged fixture still publishes
4, 4, 3, 3, 2 at 286 versus 244 fixed and 352 versus 310 with veto 4.
All five veto positions recovered. Nine windows with zero, one and two
adjacent steps cost fixed rolling 568, 550 and 532 against direct 550.
The earlier adjacent-only selection cost 572, 555 and 537. The same
starts now cost 477, 484 and 478 using stride two. The old miss and tie
controls still run with the larger gaps widened to three or more.

## Earlier FAIR 2 replay

2026-12-15 · [Launcher](os/FAIR.md) · [Zephyr workqueues](https://docs.zephyrproject.org/latest/kernel/services/threads/workqueue.html#defining-and-controlling-a-workqueue)
separate draining and resubmission. [Linux 6.17 NAPI](https://docs.kernel.org/6.17/networking/napi.html#datapath-api)
distinguishes exact budget use from completion. Kept releases outside
the slot on a publication clock. Both FIFOs published `111100` with
one guard stop. All 12 veto positions recovered. At A:3 the private
retry stayed at tick 4. Staged cost was 91 versus 65 best fixed and
101 versus 81 with that veto. Continuous service cost 73 versus 65.
The largest trial used 129 attempts and 258 pair steps. Earlier host
examples took 11.69–11.85 s. Guest compatibility remains unconfirmed.

## Earlier single stream replay

2026-12-15 · [COOP](os/APP.md) · [Zephyr scheduling](https://docs.zephyrproject.org/latest/kernel/services/scheduling/index.html)
allows immediate resumption after `k_yield()` without eligible peers.
[Linux sched_ext](https://docs.kernel.org/7.1/scheduler/sched-ext.html)
separates `enable_seq` from current state and restores fair scheduling
on failures. Track activations and actual service separately. All 1,792
small replays matched independent wait and endpoint checks. COOP lost
38 to 30 units on six samples and 47 to 39 with veto 3. On alternating
eight-ready and eight-quiet bursts over 64 samples, delay 1 won 402
to 417 while delay 2 lost 354 to 321. Equal event weights can change
the result. The earlier host examples took 12.29–12.82 s including
builds. No guest gain established.

## Earlier offline RV64 planner

2026-12-15 · [rv1](os/README.md) · [Fixture](os/contract.json).
The [ISA](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
defines signed comparisons. [Peek §§4.1–4.2](https://sandcat.cs.washington.edu/web/papers/peek-mullen-pldi16.pdf#page=5)
checks live outputs after dataflow analysis. Here the caller supplies
a1 liveness. Require full task, bytes and assigned fuel equality. The
20 Wasm and 38 planner invocations passed, including live scratch,
low fuel and rollback. Both launcher examples selected `13257500`
at fuel 1 with dead a1. All 128 RV64 test rows ran. No caller proof,
persistent cache or guest timings.

## Earlier Crossing saved solutions

2026-12-15 · [Replay guide](retro/README.md#check-a-saved-solution).
[JSoko](https://jsokoapplet.sourceforge.io/help/level-menu.html) can export
a partial history. [NetworkX 3.7](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.shortest_paths.generic.all_shortest_paths.html)
enumerates shortest simple paths. Accept revisits and check the supplied
1–256 letters from the start through first victory. With wall 8, `RD`
still won and `DR` failed immediately across JSON, PCK and GBA.
The retro smoke test, guide and 174,592 independent short walks passed,
as did the earlier optimizer and NES smoke checks. No engine or hardware
claim. The prior request covered first failure and first victory.

## Earlier Crossing comparison replay

2026-12-15 · The earlier check covered one generated route of at most
63 steps and skipped changed endpoints with `valid: null`.

- [NetworkX 3.7 is_path](https://networkx.org/documentation/stable/_modules/networkx/classes/function.html#is_path)
  applies `all` to adjacency checks over consecutive node pairs. Its Boolean
  result gives neither a failure location nor a required destination. Use
  the old route in traversal order and report the first blocked target,
  even when another edited wall has a lower cell index.
- [Godot 4.3 AStarGrid2D](https://docs.godotengine.org/en/4.3/classes/class_astargrid2d.html)
  uses `DIAGONAL_MODE_NEVER` for orthogonal paths. `get_id_path` searches
  for an ordered path and can return a closest reachable endpoint with
  `allow_partial_path=true` (default false). A fresh search can bypass a
  newly blocked step. Require the original route to reach the same goal.

All nine format pairs passed. `RR` hit cell 1 while `DRRU` still worked.
Two added walls blocked the old route at 61 before 53. An independent
walk matched all 692,040 ordered pairs of connected 3×3 corner boards
sharing endpoints, with 579,136 successes and 112,904 blocks. The earlier
proof request covered the first new wall on a generated route.

## Earlier Crossing comparison

2026-12-15 · [Git diff](https://git-scm.com/docs/git-diff) uses two paths
with `--no-index` and exits 1 for differences. [OpenBSD cmp](https://man.openbsd.org/cmp.1)
lists one-based byte positions with `-l`. Compare decoded cells by zero-based
index instead, separate endpoint edits and reserve exit 1 for refusals.
The original tests covered 64 simultaneous changes, move deltas of ±2 and
128 individual cell edits in both directions. Opening index 3 changed
only byte 774 in one-based `cmp` output. The prior proof request concerned
enumerating exactly the unequal cells once each in ascending order.

## Earlier Crossing route inspection

2026-12-15 · [Godot 4.3 AStarGrid2D](https://docs.godotengine.org/en/4.3/classes/class_astargrid2d.html)
allows diagonals by default. A host should use `DIAGONAL_MODE_NEVER`
and disable partial paths.
[NetworkX shortest_path_length](https://networkx.org/documentation/stable/_modules/networkx/algorithms/shortest_paths/generic.html)
counts edges for unweighted pairs. The shared breadth-first search
visits at most 64 cells in left, right, up, down neighbor order.
Inspection matched across formats. An independent 3×3 Floyd–Warshall
sweep checked 6,792 routes and 2,424 disconnected pairs with all other
cells blocked. The prior research request covered replay soundness
for up to 63 steps, leaving optimality open.

## Earlier Crossing round trip

2026-12-15 · [Godot 4.3 PCKPacker](https://github.com/godotengine/godot/blob/4.3-stable/core/io/pck_packer.cpp)
pads paths to four bytes and data to 32 by default.
[PackedSourcePCK](https://github.com/godotengine/godot/blob/4.3-stable/core/io/file_access_pack.cpp)
adds the data base to entry offsets. Reconstruct the complete one-entry
format 2 envelope including MD5 and padding. Store only canonical board
JSON and rebuild from source. [gbafix](https://github.com/devkitPro/gba-tools/blob/master/src/gbafix.c)
covers only 0xA0–0xBC in the header complement calculation. Compare all
958 fixed bytes instead. [mGBA recognition](https://github.com/mgba-emu/mgba/blob/0.10.5/src/gba/gba.c)
does not establish BIOS boot. The blank-logo sample targets direct entry.

The earlier 1,024 → 352 → 1,024 byte round trip preserved both formats.
All 4,032 ordered open-board endpoint pairs round-tripped and single-bit
changes at each fixed position were refused. Local instruction checks
covered the generated sample only. A separate proof request covered
66-byte record recovery and isolating cell edits to offset 2 + i.

## Earlier NES inspector

2026-12-15 · [JSNES](https://raw.githubusercontent.com/bfirsh/jsnes/master/src/rom.js)
can leave short banks zero-filled and drops the upper mapper nibble on
dirty legacy headers. [FCEUX](https://fceux.com/web/help/InesHeaderEditor.html)
allows header edits and warns they may break loading. The
[offline inspector](nes/README.md) reads 16 header bytes and file size,
requires exact mapper 0 layout and declines repair. The earlier flag sweep
accepted only byte 6 values 0–3 with byte 7 zero. A 24,592-byte fixture
gave offsets 16 and 16,400. A DOM stand-in exercised selection changes,
but native browser operation and playability remain untested. ROM Lab can
consume `inspectNESFile` and `nes-layout-v1`. Integration is unconfirmed.
A later proof could establish contiguous banks ending exactly at EOF.

## Earlier optimizer increment

2026-12-15 · [WABT wat2wasm](https://github.com/WebAssembly/wabt/blob/main/src/tools/wat2wasm.cc)
validates WAT by default, supports `-v` and names output with `-o FILE`.
[Binaryen wasm-opt](https://github.com/WebAssembly/binaryen/blob/main/src/tools/wasm-opt.cpp)
offers `-O3 -o FILE`, size-based `--converge` and execution via `--fuzz-exec`.
Neither validation nor size convergence proves equivalence. Kept JSON preview
and exclusive output creation with `Wide.recompile` as the only transform.

The original quickstart and 20 smoke invocations passed, including signed
and maximum-sized inputs, a second pass, malformed modules, collisions
and stack or magnitude refusals. The fixed profile caps input at 155 bytes,
stack depth at three and magnitude at 20000 with 81 source steps. Proofs
cover the restricted model and VM contract only. CLI glue and general Wasm
remain outside them. Independent depth-three and depth-four fixtures
remain useful for separating stack and magnitude diagnostics.
