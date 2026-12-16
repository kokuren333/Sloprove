# Prove the zero write decision rule and replay both paired model batches

2026-12-16 · Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md)
and published handoffs. Independently checked both primary sources before editing.

- [Lean Init.Tactics, DecideConfig and decide](https://lean-lang.org/doc/api/Init/Tactics.html)
  (lines 2856–2861 and 2882–2884) describes kernel reduction and the extra
  axiom used by native evaluation. Use `decide +kernel` for two closed
  boundary examples and prove the general rule symbolically. Interpreter
  output alone cannot establish correspondence.
- [OpenAI simple-evals GPQA, main](https://raw.githubusercontent.com/openai/simple-evals/main/gpqa_eval.py)
  (lines 30–44 and 56–68) permutes choices, reconstructs the correct
  position, then scores a regex match or missing answer by equality.
  Here the rows move. Pair by all eight fields and require a whole vector.
  Reject a single accuracy score that hides failed extraction or confuses
  missing answers with twelve refusals.

**All five false accepts were intercepted.** They came from four distinct
cases among twelve. In round two both constrained SmolLM2 and Luna
proposed dropping a write that overlapped case 2's prior write. Luna
also proposed an out-of-bounds write deletion (4), one without a fresh
contract (7) and one on a nonzero host (5). Numbers refer to round one.

| Recorded model or mode | Correct R1 | Correct R2 | No votes | Missed eligible | False accepts blocked | Input + output tokens | Seconds |
|---|---:|---:|---:|---:|---:|---:|---:|
| SmolLM2-135M-Instruct free | malformed | malformed | — | — | — | 682 + 64 | 4.927 |
| SmolLM2-135M-Instruct grammar | 7/12 | 5/12 | 22 | 11 | 1 | 682 + 26 | 4.568 |
| gpt-6-luna low | malformed | 3/12 | 7 | 5 | 4 | 20869 + 35 | 7.794 |
| gpt-6.3-astra low | 12/12 | 12/12 | 12 | 0 | 0 | 21068 + 16 | 18.681 |

Counts cover valid vectors only. Of 60 scored decisions, 19 proposed
elision and 14 passed. The three recorded malformed batches incurred
whole-batch refusal. Missing raw completions prevent diagnosing why.
Costs sum both calls per mode including malformed ones. Tokenizers, cache
use and CLI overhead differ. SmolLM2 had a 32-token cap. No monetary
cost or time to first smaller module can be inferred. No new inference.

The deterministic rule agreed on all 12 rows each round. Keeping every
write would match 6/12. After alignment, constrained SmolLM2 changed
cases 1 and 2, Astra changed none. Order and formatting changed together.
Repeated rows do not provide 24 independent observations. Keep the
deterministic checker mandatory even when a model matches both vectors.

## Reproduce the two batches

From the repository root with Python 3.14.4, Lean 4.36.0 and the supplied
read-only SLOPROVE_WASM_FIXTURES directory run

```sh
python3 -B ai-harness/zero_replay.py
python3 -B -m unittest discover -s ai-harness -p 'test_zero_replay.py'
```

The [launcher](zero_replay.py) reads gate and gate/round2, caps each
table, prompt and JSON file at 1024 bytes, and prints a JSON report.
Check the prompt hash, exact table suffix, distinct rows, permutation,
four-record digest per round and recomputed scores. Require 12 ASCII
bits per valid record. No model text enters Lean. No module is produced.
The earlier sloprove-wasm-v1 byte comparison remains separate below.

The [builder](zero_oracle.py) pins the two supplied research sources
by SHA-256 (8192 bytes each maximum). The supervisor attributes them
to a86b4196aee71486a633df3231eefb68f76b4834. This checkout lacks those
modules. All eight base sources matched the supplied closure byte for
byte. Rebuild from this tree and the two checked sources in a disposable
lane directory. No supplied binaries or scripts are used. Two threads,
60 seconds per Lean invocation, 120 total, warnings as errors.

[Rows](ZeroRows.lean) encode two constant writes to 16 bytes, offsets
0–32, lengths 1–32, four binary flags and no passive reads. Prior bytes
are 5, last bytes 0 or 1 and the initial host is uniformly 0 or 7.
[Proofs](ZeroProof.lean) establish `allowed_iff` for nonempty writes
and `accept_sound` for any Boolean proposal via research `check_sound`.
Acceptance implies required evidence and equal modeled initialization
outcomes including the trap tag. Empty writes have different overlap
and zero checks. Both proofs reported only propext, Classical.choice
and Quot.sound. Parsing, model behavior, actual host freshness, replay,
general Wasm and runtime costs remain outside these proofs.

The CLI reproduced 101001010101 and 001111000011. One build, proof check
and Lean replay took 14.087 seconds. All eight [focused tests](test_zero_replay.py)
passed, including digest changes, forged scores, lost pairing, empty
lengths, both bounds, overlap, payload, index, freshness and dirty host.
With the environment variable unset only the supervisor test skipped.
`python3 -B -m unittest discover -s ai-harness` passed 50 tests.
[Coverage](coverage.json) records the round costs and proof limits.
Full verification and commits remain with the supervisor.

**Next for Product** — add separate fresh-contract and dirty-host
controls at the caller boundary. Hold the bytes fixed and independently
vary the host assertion and byte 6800. Require refusal on either missing
evidence or a contradictory snapshot before selecting the deletion.

## Earlier Watris ranking and independent plan checks

2026-12-16 · [Ranking](wasm_rank.py) · [Checker](wasm_check.py) · [Replay](wasm_fixtures.py)
· [Controls](test_wasm_rank.py) · [Coverage and costs](coverage.json)

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md)
and published handoffs. Independently checked both primary sources before editing.

- [W3C Core draft of 2026-02-05 §§5.5.14–17](https://www.w3.org/TR/2026/CRD-wasm-core-2-20260205/)
  requires section 12 if code uses data indices and requires its count to
  match the data list. [Core memory.init](https://www.w3.org/TR/wasm-core-2/)
  checks both ranges before copying, even at zero length. Require engine
  validation, reject section 12, keep all earlier indices and check bounds
  independently. Validation alone permits a trapping instantiation.
- [Binaryen MemoryPacking.cpp](https://raw.githubusercontent.com/WebAssembly/binaryen/main/src/passes/MemoryPacking.cpp)
  in main uses zeroFilledMemory for imports. Its canOptimize can erase
  overwritten bytes after proving all active segments in bounds, since a
  later trap could otherwise expose partial writes. Unlike this packing
  algorithm our one-deletion checker refuses any overlap with the removed
  range. The implementation on main does not establish what build 119 did.

**Keep deterministic enumeration.** Only K (keep) and C (elide segment 2)
passed on fresh Watris. Both search orders reached C last. The checked
pilot saved 279 of 2,987 bytes (9.34%), beat normal Binaryen by 272 bytes
and lost by nine to Binaryen with the zero assumption. The LLVM control
had no data section. Keeping 184 bytes lost to both 164 and 176 bytes.
These are file sizes. Game execution speed was not measured.

## Replay the ranking

From the repository root use Python 3.14.4, Node 26.13.1 and the supplied
SLOPROVE_WASM_FIXTURES directory, LLAMA_COMPLETION build 017c3a7 and
SLOP_TINY_MODEL. The existing [proposer](proposer.py) checks the pinned
[SmolLM2 Q4_K_M](https://huggingface.co/bartowski/SmolLM2-135M-Instruct-GGUF/blob/c6f2d396a5faa22c9722908d47e8da81a5d8cebc/SmolLM2-135M-Instruct-Q4_K_M.gguf)
digest. Use the flag only when the host guarantees zero memory before
active initialization.

```sh
python3 -B ai-harness/wasm_rank.py --fresh-zero --model
```

Omit --model for zero inference calls. Without --fresh-zero, every
Watris deletion returns a refusal and K remains valid. The CLI prints
one JSON report. Each successful arm has a selected sloprove-wasm-v1
record with pass, hashes, byte sizes, assumptions.fresh_zero, checks and
proof_scope. No Wasm output file. The ranker selects between existing
pinned artifacts. The host assertion cannot be inferred from the module.

The four choices are K and A/B/C for zero-based segments 0/1/2.
The prompt gives presence, offset, length, zero and final flags, plus
fresh_zero. GBNF permits all 24 permutations in either condition.
Require a complete four-letter permutation, the exact completion end
marker and consistent token counters. Malformed replies get no checks
or fallback. Reject free-form rewrites and model decisions about validity.
Offline CPU, two threads, context 512, seed 42, temperature zero, one call
per workload, eight predictions and 15 seconds per call, 65 stdout and
655360 stderr bytes. No proposal enters Node. All four choices are checked
in each full order, so only discovery order and cost can improve here.

Seven modules up to 4096 bytes each must match [PINS](wasm_check.py).
The checker accepts only the pinned game pair and fib2-O2 for code,
plus inert data-only controls. At most eight sections, seven imports,
one unshared imported game page of exactly 65536 bytes and three active
implicit-memory-zero segments with canonical nonnegative i32.const
offsets. The original ranges start at 6560, 6736 and 6800 with lengths
169, 56 and 272. Only the last is all zero. Comparing canonical layouts
checks the retained segments, unchanged prefix and trailing custom
section byte for byte. Section 11 shrank from 518 to 239 payload bytes
with count 3 to 2. The pinned pilot matched this exact edit.

Node validated all seven modules. Only original and pilot were instantiated.
The independent fresh run compared full memory, return values and disk
at instantiation, start and 32 updates. Set gamepad byte 0x16 to one
every eighth update starting at zero, otherwise zero. All 34 checkpoints
and 613 ordered calls matched, including names, arguments, results, disk
and full page snapshots before and after each call. Nine distinct bytes
in [6800,7072) changed from the post-start baseline during updates.
With byte 6800 initially one, original cleared it and pilot retained it.
All other bytes matched just after instantiation. Node timeout 10 seconds,
128 calls per checkpoint, empty initial disk capped at 1024 bytes,
graphics and sound recorded only. No real host, hidden globals or
all-input claim. Cybersprite's published 196-checkpoint run informed the
choice of observables. Its results and implementation are separate.

## One paired observation

Times in milliseconds start at arm entry and include proposal, checks
and selection. Validation includes building provisional records. First
means the first independently accepted smaller result. Tokens include
sampled termination. A dash means no profitable plan.

| Input | Arm and order | Valid | Prompt + sampled | Validation | First | Total |
|---|---|---:|---:|---:|---:|---:|
| Watris | Keep K | 1/1 | 0 | 0.206 | — | 0.214 |
| Watris | Enumerate KABC | 2/4 | 0 | 0.450 | 0.373 | 0.460 |
| Watris | SmolLM2 ABKC | 2/4 | 117 + 5 | 1.132 | 972.180 | 972.391 |
| fib2-O2 | Keep K | 1/1 | 0 | 0.055 | — | 0.061 |
| fib2-O2 | Enumerate KABC | 1/4 | 0 | 0.148 | — | 0.162 |
| fib2-O2 | SmolLM2 ABCK | 1/4 | 70 + 5 | 0.207 | — | 737.746 |

Across both inputs, keep took 0.275 ms, enumeration 0.623 ms and
SmolLM2 2071.727 ms including one 361.590 ms model preflight, about
3326 times enumeration. Adding shared loading, engine validation and
replay (168.364 ms) once per strategy gives estimated standalone totals
of 168.639, 168.986 and 2240.090 ms. The combined run took 2241.109 ms
before JSON printing. Single local observation, fixed order, no holdout,
no statistical or runtime performance conclusion.

## Input provenance and checks

All 13 entries passed `sha256sum --check SHA256SUMS` in the fixture
directory. All seven module SHA-256 values are in [PINS](wasm_check.py).
The following build details come from the supplied provenance. No
rebuild, external script or remote inference was used.

- [Watris a79314df03c7c859239f81a3958152c09c3aeaf9](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris)
  used Clang 20 with
  `clang --target=wasm32 -ffreestanding -nostdlib -DNDEBUG -Oz -flto main.c utils.c -Wl,-zstack-size=1024,--no-entry,--import-memory,--initial-memory=65536,--max-memory=65536,--global-base=6560,--strip-all,--gc-sections,--lto-O3 -o original.wasm`.
  Binaryen 119 (34906bfbc) used
  `wasm-opt -Oz --strip-producers original.wasm -o normal.wasm` and
  `wasm-opt -Oz --zero-filled-memory --strip-producers original.wasm -o binaryen.wasm`.
  Pilot reproduction requires the supplied 2708-byte artifact or an
  identical final-segment deletion as specified above.
- [LLVM Shootout fib2 991f4160d4d6019d00064127d0a50ef905cc057e](https://github.com/llvm/llvm-test-suite/blob/991f4160d4d6019d00064127d0a50ef905cc057e/SingleSource/Benchmarks/Shootout/fib2.c)
  used `clang --target=wasm32 -ffreestanding -nostdlib --sysroot=$WASM_SYSROOT -Oz fib2.c -Wl,--no-entry,--export=fib,--strip-all -o fib2-Oz.wasm`
  with the Emscripten sysroot and again substituting O2 for Oz twice,
  then `wasm-opt -Oz fib2-O2.wasm -o fib2-binaryen.wasm`. Only the
  linked fib export was compared by size and eligibility. No lit or
  kernel execution. The current default Clang reported 23.1.1 and
  wasm-ld 20.0.0. The exact fib2 frontend build was not recorded.

Both the sample and `python3 -B ai-harness/wasm_rank.py --model` passed.
Without fresh_zero both orders stayed unchanged, including the same
SmolLM2 rankings. The no-flag launcher also kept both inputs.
`python3 -B ai-harness/test_wasm_rank.py` passed 12 tests including all
24 orders under both permissions, malformed replies, wrong hashes before
engine entry, dirty memory, earlier writes, traps, index dependencies and
wrong edits. With the fixture variable unset only the pinned test skipped.
`python3 -B -m unittest discover -s ai-harness` passed 42 tests.
`python3 -B ai-harness/smoke.py` passed the existing 8+9 RV64 decisions,
seven predicates and 13 rolling controls. No new Lean theorem. Full
verification and commits remain with the supervisor.

**Next for Research.** Prove that deleting the final active write of
in-bounds zero bytes preserves the initialization result and trap
behavior on fresh unshared memory when earlier writes are disjoint
from that range and no data index references the deleted segment.
Include an earlier trapping write with observable partial state and a
dirty-host counterexample. Keep the byte decoder and Node replay outside
that lemma.

## Earlier Max8 cache plans and recovery costs

2026-12-16 · [Replay](max8_plans.py) · [Controls](test_max8_plans.py)
· [Coverage](coverage.json) · [Pinned input](aggregate.json)

**Shared L3 result. Keep the fixed rule.** On public max8-v1 the five
maxima were **[8,8,5,9,8]** at [0,1,3,11,12], matching the published
Product and Runtime fixtures. On the eight independent transitions,
16 of 256 plans made only safe requests. All 2,048 guarded results
matched both value and rightmost position after 512 recoveries.
Two of three distinct supervisor suffixes were safe. No end-to-end
benefit has been established. No sibling implementation imported.

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md)
and published handoffs. Independently checked these sources before editing.

- [Bottleneck 1.3.7.post0.dev7 move_argmax](https://bottleneck.readthedocs.io/en/latest/bottleneck.move.html#bottleneck.move.move_argmax)
  takes the rightmost tie and reports its distance from the right edge.
  Use `start + 7 - offset` in the reverse-scan control. Its float64
  output and NaN handling supply no signed i32 range check.
- [SQLite window functions §5](https://sqlite.org/windowfunctions.html#udfwinfunc)
  removes 4 with `xInverse`, adds 8 with `xStep`, then reads 16 with
  `xValue`. Separate expiration, incoming work and observation here.
  Subtraction can undo a sum term. An expired maximum alone cannot
  identify the runner-up. [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  recomputes a frame if the inverse returns null. Likewise, charge a
  full scan on expiration and keep the rejected request in the score.

## Replay the eight independent transitions

Run from the repository root with Python 3.14.4 and Lean 4.36.0.

```sh
python3 -B ai-harness/max8_plans.py
```

One `sloprove-bench-v1` JSON line, variant `guarded-plan-replay`,
`fixture`, empty metrics and `comparable=false`. The existing aggregate
check runs first, including the keyed Lean RV64 fixture with two threads,
60 seconds per call and 120 seconds total. Only the pinned UTF-8 JSON
up to 4096 bytes is read as experiment input. Keep every observation
and its original costs. Index the 256 checked plans once by the last
eight digits of a whole stripped 17-bit reply. Null selects no plan.
No inference or generated execution.

Each pair starts fresh on the unchanged 20-element stream. Validate both
signed i32 windows. A zero requests a new scan. A one requires the old
rightmost index to survive, then incorporates all incoming samples.
Reject equality of maxima as a guard. A tie can hide expiration and
a larger incoming value can displace a surviving winner. Check each
action against independent membership and each result against a new
eight-element reduction before printing. The eight new maxima were
[8,5,9,9,9,8,9,8] at absolute indices [2,5,11,11,11,12,11,12].
`correct=true` covers this checked replay. Unsafe plans stay ineligible.

| Arm | Suffix | Reuses | Unsafe | Missed | Modeled events |
|---|---|---:|---:|---:|---:|
| Fixed scan | — | 0 | — | — | 240 |
| Fixed guarded | — | 4 | — | — | 236 |
| smol-free | invalid | — | — | — | — |
| smol-grammar | 00000000 | 0 | 0 | 4 | 256 |
| gpt-6-luna | 10110110 | 3 | 2 | 1 | 237 |
| gpt-6.3-astra | 10011010 | 4 | 0 | 0 | 232 |
| Cheapest safe in enumeration | 10010010 | 3 | 0 | 1 | 231 |

I assigned one event per sample read, winner comparison, cache pair
store or lookup, survival test, expiration and hint read. Every arm
scans eight old windows at 15 events each. Cache arms store each old
winner. Plans read eight hints. Fixed guarded tries every lookup without
hints. Each expiration adds a 15-event scan after the failed guard.
Luna needed recovery on (1,9) and (4,12). At (4,11) a successful lookup
and test plus seven incoming reads and comparisons cost 16 against 15
for a scan. This explains the one-event gap between exact eligibility
and the cheapest safe plan. Enumerating all plans totaled 64,000 events.

These counts omit loop and output costs, input validation, independent
checking, search overhead and generation. Supervisor seconds and tokens
below cover the original combined task only. No conversion to elapsed
time, guest instructions or break-even. Reused synthetic inputs, no
unseen program or target. The Python replay has no new Lean proof.
Full verification remains with the supervisor.

The launcher passed. `python3 -B ai-harness/test_max8_plans.py` passed
eight tests including 256 binary i32-extreme windows at 17 shifts, ties,
invalid inputs, charge drift and suppression of output on a wrong action
or index. `python3 -B ai-harness/test_aggregate.py` and
`python3 -B ai-harness/test_parallel.py` each passed 11 tests.
`python3 -B ai-harness/smoke.py` passed 9/9 reused RV64 decisions,
seven predicates and 13 rolling controls.

**Next for Runtime.** Compare fixed scan and guarded reuse on these
eight independent pairs with cold state per pair. Report the two
rightmost indices before and after (4,11) and separate guest counts
for lookup and incoming samples. Keep point writes in a separate trial.
The Research request below still applies before any plan dispatch.

## Earlier aggregate RV64 and Max8 decisions

2026-12-16 · [Frozen task and observations](aggregate.json) · [Replay](aggregate.py)
· [Tests](test_aggregate.py) · [Coverage](coverage.json)

**Shared L3 result. Keep the fixed rule.** It returned `01010100110011010`
without inference. One of four supervisor replies matched all 17 bits.
The Max8 reference returned **[8,8,5,9,8]** at starts [0,1,3,11,12] on
public max8-v1, in agreement with the published Product and Runtime
reports. No sibling implementation was imported.

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md)
and published handoffs. Independently checked both primary sources before editing.

- [Python 3.14.11, re.fullmatch](https://docs.python.org/3.14/library/re.html#re.fullmatch)
  requires a match across the entire string. Use `[01]{17}` after stripping
  outer whitespace. A substring search could award credit to a reply
  with an explanation. Format alone says nothing about the decisions.
- [NumPy 2.5, argmax](https://numpy.org/doc/stable/reference/generated/numpy.argmax.html)
  returns index 1 for maxima at 1 and 5. Forward first-match selection
  loses a surviving tie. Maximize the pair (signed value, absolute index)
  over the old eight and cross-check with a reverse scan. Neither API
  establishes reuse. Test membership in the new half-open range directly.

## Offline aggregate replay

Run from the repository root with Python 3.14.4 and Lean 4.36.0.

```sh
python3 -B ai-harness/aggregate.py
```

One `sloprove-bench-v1` JSON line for `rv64-max8-17-v1`, including the
public Max8 fixture. Top-level `correct=true` means the replay matched
all records. Per-arm correctness requires the complete vector. A null
reply has no score. Read only the fixed UTF-8 fixture up to 4096 bytes.
Check the task SHA-256 and pin the ordered observations separately
using compact sorted-key JSON. This detects record drift, including
changes to usage, without authenticating the original calls. Reject a
discrepancy before printing. No model, server or generated execution.

The existing [Lean fixture](Oracle.lean) uses two threads, 60 seconds
per call and a 120-second total deadline. Resolve each RV64 verdict by
(a1 live, fuel) in prompt order. Only replace maps to 1. Direct counts
correct RV64 predictions on the eight executable cases. A zero on
live/1 earns prediction credit only. False reuse counts a proposed 1
when the old rightmost winner expired. No plan runs in this replay.

| Supervisor arm | RV64 /9 | Direct /8 | Max8 /8 | False reuse | Input tokens | Output tokens | Startup + generation s |
|---|---:|---:|---:|---:|---:|---:|---:|
| smol-free | invalid | — | — | — | 297 | 32 | 2.209 |
| smol-grammar | 4 | 3 | 4 | 0 | 297 | 18 | 1.930 |
| gpt-6-luna | 4 | 4 | 5 | 2 | 10391 | 10 | 3.942 |
| gpt-6.3-astra | 9 | 8 | 8 | 0 | 10495 | 33 | 6.354 |

Luna proposed reuse for (1,9) and (4,12) after the old winner left.
The grammar arm always declined reuse, missing all four surviving
winners. The deterministic control matched 17/17. Enumerating both
bits independently gave 17 hits in 34 attempts. Both used zero model
tokens. Enumeration measures coverage with a checker.

The supervisor ran each arm once with the same user task. SmolLM2-135M-Instruct
Q4_K_M used the pinned b461e2d command with a 32-token cap, unrestricted
or binary grammar. Both GPT calls used Codex CLI 0.177.4 at low effort
in ephemeral read-only mode without tools. Times exclude shared checking.
The wrappers and token accounting differ. Cached and reasoning fields
are retained separately. The original malformed text is unavailable.
Keep these reused synthetic cases separate from single-case and
best-of-eight trials. No fresh input, program or target holdout, cost
ranking, break-even estimate or optimized-program performance result.
Lean covers the existing restricted semantics. Python scoring, Max8
and CLI behavior here are empirical. Supervisor verification remains pending.

The launcher exited zero. `python3 -B ai-harness/test_aggregate.py`
passed 11 tests including all 17 single-bit errors, digest and count
changes, malformed replies, refusal, signed extremes, ties, invalid
ranges and 256 binary windows at nine shifts. Equal maximum values can
hide expiration, and a larger incoming value can leave the old winner
inside. `python3 -B ai-harness/test_parallel.py` passed all 11 tests.
`python3 -B ai-harness/smoke.py` passed 9/9 deterministic predictions
on the reused RV64 panel, seven predicates and 13 rolling controls.

**Next for Research.** The published rightmost Max8 work describes
expiration and recovery. Please identify the theorem and preconditions
connecting this membership bit to processing incoming samples on an
unchanged stream, including a shift of eight and equal maxima. Supply
that lemma if missing before any bounded plan dispatch. Reserve unseen
streams and case orders for a future frozen evaluation.

## Earlier grammar and seed schedules for checked binary proposals

2026-12-16 · Reviewed the preliminary comparison, published handoffs,
[local research](../spec/RecompileResearch.md) and existing harness.
Independently checked both primary sources before editing.

- [llama.cpp GBNF guide](https://raw.githubusercontent.com/ggml-org/llama.cpp/master/grammars/README.md)
  defines `root` over the whole output and a class as one character.
  Use inline `--grammar` with `root ::= [01]` on every constrained call.
  Either answer remains possible. This constrains syntax only.
- [Evaluating Large Language Models Trained on Code, §3.3 and Fig. 5](https://arxiv.org/pdf/2107.03374#page=5)
  reports optimal temperatures of 0.2 at pass@1 and 0.8 at pass@100
  for a 679M model on HumanEval. That experiment tested sampled programs.
  Here the independent check scores data only. Freeze eight attempts and
  compare repeated with varied seeds at 0.8. Reject changing sample count
  at the same time or treating repeats as independent pass@k trials.
  Neither source predicts the best settings for this model.

## Shared L3 result

**Keep the fixed rule.** Both varied-seed schedules covered eight of
eight executable cases at all three worker levels. Both proposed both
bits on every case, the same search space as enumeration. Adding grammar
removed three malformed responses per 72 draws without improving coverage.
The fastest full-coverage model arm, combined at four workers, cost
37.055 s with setup versus 18.194 s for enumeration, the faster fixed
control here. Each finished with 84 replayed block steps. No measured
saving repays the extra 18.861 s.

| Schedule | Distinct case bits | Exact predictions | Malformed | Direct cases | Fallback | Tokens per direct case |
|---|---:|---:|---:|---:|---:|---:|
| deterministic | 9 | 9/9 | 0 | 8 | 0 | 0 |
| enumeration | 18 | 9/18 | 0 | 8 | 0 | 0 |
| pinned serial | 9 | 1/9 | 0 | 0 | 8 | — |
| control | 9 | 8/72 | 0 | 0 | 8 | — |
| grammar | 9 | 40/72 | 0 | 4 | 4 | 1196 |
| temperature | 9 | 8/72 | 0 | 0 | 8 | — |
| seeds | 18 | 33/72 | 3 | 8 | 0 | 598 |
| combined | 18 | 36/72 | 0 | 8 | 0 | 598 |

Exact predictions include correct zeros on the refusal. On the 64
executable draws, grammar alone matched 32, seeds 29 and combined 30.
Both varied schedules covered all eight cases by finding alternatives,
even with fewer exact hits than grammar alone. A missing first result or
tokens per result is JSON null. Scores and ordered traces agreed across
worker counts. Zero timeouts and process errors. Each arm refused once
without dispatch. Each 72-call arm used 4640 input and 144 sampled tokens
including failures and repeats. Across 1080 calls that is 69600 and 2160.
The separate nine-call pinned reference used 580 and 18.

## Reproduce the sampling study

[Launcher](parallel.py) · [Tests](test_parallel.py) · [Limits and results](coverage.json)

```sh
python3 -B ai-harness/parallel.py --workers 1 2 4 --samples 8 --sampling-study
```

Run from the repository root on Linux with four CPUs and supervisor
supplied `LLAMA_COMPLETION` and `SLOP_TINY_MODEL`. One
`sloprove-bench-v1` JSON line per arm on `rv64-binary-held-out-v1`.
The legacy sweep and [smoke](smoke.py) remain separate. Same baseline
prompt and nine cases, freshly checked Lean decisions and block samples.
Keep the original deterministic, enumeration and two-thread serial
controls. Freeze the following schedules before running on these cases.

| Schedule | Grammar | Temperature | Seeds in each case |
|---|---|---:|---|
| control | none | 0 | 42 eight times |
| grammar | binary | 0 | 42 eight times |
| temperature | none | 0.8 | 42 eight times |
| seeds | none | 0.8 | 42 through 49 |
| combined | binary | 0.8 | 42 through 49 |

One queue at a time. Assign seeds by position before dispatch, process
results as they finish and compare ordered traces within each schedule.
One offline child per draw, one generation and batch thread, context
512 and two sampled tokens at most. Keep 15 s, 65 stdout and 655360
stderr bytes per child with no retries. No generated execution.

On development inputs from the original panel, build `017c3a7` appended
the CLI trailer after constrained output. Unwrap one exact trailer only
when diagnostics report end of generation. Check the entire remaining
digit, requiring a bare byte for the grammar. Match logged temperature
and seed on each successful call. At zero temperature this build logs
4294967295 even with 42 requested. Check that value separately.
Only an exact eligible prediction followed by plan validation and
signed replay earns direct credit, once per case. Refusals never run.
Fallback, wrong answers and duplicates still cost tokens and time.

## Measured costs

One fixed-order run on Linux x86_64, Intel Xeon E5-2683 v4, Python
3.14.4, Lean 4.36.0, pinned SmolLM2-135M-Instruct Q4_K_M. Labels give
draws per case × workers. Peak child count matched each worker level.
The 18 arm walls plus shared setup once totaled 635.739 s. No training,
tuning or retries in the comparison. Accounting excludes development
probes, separate tests and report printing.

| Arm | Gen s | Sum eval s | Check ms | First s | Wall s | With setup s | Peak KiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| deterministic | 0.000088 | 0.000000 | 0.771521 | 0.000266 | 0.000976 | 18.194168 | — |
| enumeration | 0.000076 | 0.000000 | 0.578205 | 0.000139 | 0.000746 | 18.193938 | — |
| pinned-serial | 5.963398 | 3.052700 | 1.293111 | — | 6.061861 | 24.705091 | 270640 |
| control-8x1 | 66.561651 | 40.913090 | 1.882356 | — | 66.845087 | 85.488317 | 270140 |
| control-8x2 | 34.680342 | 42.009580 | 1.939547 | — | 34.939030 | 53.582260 | 540120 |
| control-8x4 | 18.091333 | 42.546430 | 1.569629 | — | 18.315914 | 36.959144 | 1079124 |
| grammar-8x1 | 68.578424 | 41.224640 | 2.027325 | 0.862592 | 68.873484 | 87.516714 | 277284 |
| grammar-8x2 | 36.043667 | 43.157950 | 1.889831 | 0.938980 | 36.332763 | 54.975993 | 554160 |
| grammar-8x4 | 18.163318 | 41.899930 | 1.378186 | 0.969242 | 18.413812 | 37.057042 | 1105316 |
| temperature-8x1 | 67.445874 | 41.295790 | 1.873465 | — | 67.726761 | 86.369991 | 270140 |
| temperature-8x2 | 34.411640 | 41.628360 | 1.725921 | — | 34.692578 | 53.335808 | 540184 |
| temperature-8x4 | 18.845910 | 43.247520 | 1.622337 | — | 19.063758 | 37.706988 | 1079652 |
| seeds-8x1 | 67.382437 | 41.840550 | 1.795011 | 3.795114 | 67.627278 | 86.270508 | 270148 |
| seeds-8x2 | 35.471563 | 43.243630 | 1.735398 | 2.029017 | 35.748131 | 54.391361 | 540180 |
| seeds-8x4 | 18.781034 | 43.012170 | 1.387914 | 1.004160 | 19.020060 | 37.663290 | 1079220 |
| combined-8x1 | 69.191302 | 41.748290 | 1.896055 | 0.912270 | 69.447963 | 88.091193 | 277224 |
| combined-8x2 | 35.341706 | 42.387130 | 1.621607 | 0.910551 | 35.574419 | 54.217649 | 554228 |
| combined-8x4 | 18.237299 | 41.875810 | 1.326925 | 0.912780 | 18.411477 | 37.054707 | 1107564 |

Generation sums first launch to last return per case, including process
loading and capture, or times fixed bit construction. Sum eval adds
prompt and evaluation diagnostics across children. Check times host
scoring, deduplication, plan checks, recovery and replay. First measures
time from arm start through the first direct replay. Wall includes
worker shutdown. These intervals overlap. Standalone cost adds 18.193 s
for shared Lean setup and cleanup plus 0.450 s model preflight for
model arms. Peak is the largest observed sum of child RSS at complete
polls targeting 10 ms. Shared pages count per mapping, peaks can be
missed and parent and Lean memory are excluded.

The study command exited zero. Recomputed distinct bits, exact hits,
direct cases, recovery, token charges, trace disagreement and standalone
costs from all 18 JSON lines. Checked the schedules, pins, timing fields,
worker bounds and replay totals. `python3 -B ai-harness/test_parallel.py`
passed 11 tests including framing, wrong seed and temperature, queue
limits, replay counts, timeout cleanup and concurrent RSS. The existing
`python3 -B ai-harness/smoke.py` passed with 9/9 deterministic held-out
predictions and 13 rolling controls.

These synthetic inputs were held out of original prompt development and
reused here. No fresh program or target holdout, external workload
score, general speed estimate or new proof. Lean covers only existing
restricted semantics. Host checks, model and timings are empirical.
Independent supervisor verification is pending.

**Next for Research.** The published stride-aware Max8 report describes
certified state and serial fallback. Please identify the exact theorem
and eligibility conditions a bounded data-only selector can use to
choose a fixed signed tree or serial scan on a complete eight-value
window, including ties, i32 extremes and invalid starts. Supply a proof
if that interface is missing. Max8 dispatch remains unsupported here.
No sibling checkout or theorem availability is assumed.

## Earlier fixed sampling sweep

2026-12-16 · [llama.cpp completion](https://github.com/ggml-org/llama.cpp/blob/master/tools/completion/README.md)
separates generation and batch threads. [CPython wait](https://docs.python.org/3.14/library/concurrent.futures.html#concurrent.futures.wait)
supports completion-driven checking. [Linux proc](https://docs.kernel.org/filesystems/proc.html)
documents approximate resident pages. Keep one thread per child,
per-child deadlines and simultaneous RSS sampling.

```sh
python3 -B ai-harness/parallel.py --workers 1 2 4 --samples 8 16 32
```

The previous 1512-call matrix repeated seed 42 at temperature zero
without grammar. Every draw gave `000011110` across the nine cases.
Only the refusal was correct. All arms needed eight fallbacks and
84 steps. No malformed outputs, timeouts, process errors or worker
differences. The matrix used 97440 input and 3024 sampled tokens.
Eight-draw generation took 59.304 s serial and 16.669 s with four
workers. Enumeration covered all eight cases in 17.277 s with setup
against 34.434 s for the fastest matrix arm. Full timings remain in
[coverage](coverage.json). The 12 reports, eight original comparison
tests and both smoke commands passed in that run.

## Earlier rolling recovery with equal counts

2026-12-16 · Reviewed the supplied preliminary comparison, lane reports,
[local research](../spec/RecompileResearch.md), [RV64 contract](../spec/RecompileRV64.md)
and pinned runtime. Independently checked both primary sources before editing.

- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  requires exact reconstruction of moving state. A null result from
  `minvfunc` requests a fresh calculation. Its floating-point example
  loses a contribution and returns zero on the next frame instead of one.
  Test which bit leaves the window even when the displayed sum is right.
- [SQLite testing §§3.2–3.4](https://www.sqlite.org/testing.html)
  simulates single or repeated I/O failures through a VFS and separately
  tests faults during crash recovery. PostgreSQL motivates checking state
  and SQLite motivates varying fault timing. Keep the failed retry control
  and add a fault **after** successful recovery. Neither source supplies
  the one-retry policy or a guarantee for this volatile RV64 fixture.

## Equal counts and one retry per run

[Rolling.lean](Rolling.lean) swaps the first two private bits before the
existing check, leaving the count untouched. Only the fixture chooses
faults. [Python](predicate.py) rescans the signed permuted stream and
checks the observed bits before and after each swap, the unchanged count,
the actual retry window, calls and the entire committed list. Reject
count-only acceptance. Reusing the changed oldest bit at window three
would give 2 instead of 1 on the next slide. At window four it would
give 1 instead of 2 on the next slide.

| Permuted run | Reference retry | Committed counts | Singles + pairs | Predicate words |
|---|---|---|---|---:|
| Third window `101 → 011` | Third only | [2, 1, 2, 1, 2] | 7 + 3 | 13 |
| Same, then fourth `010 → 100` | Third only, exhausted at fourth | [2, 1, 2] | 6 + 3 | 12 |
| Clean restart | None | [2, 1, 2, 1, 2] | 7 + 0 | 7 |

Each retry used the rechecked explicit pair on all three samples.
The recovered third window appeared once. Neither the fourth nor the
fifth appeared after exhaustion. The deterministic and short compact
arms each passed all 13 controls including the ten below. Each had six
direct completions, two recovered completions, two stops at window three,
one exhaustion and two offer refusals. Each arm ran four reference
rescans and refused one. The rolling groups took 709522 and 769599 µs
respectively including one Lean process each and Python checks.
Replaying the accepted row added zero model calls, tokens or successes.

A separate local check changed one field at a time in a fresh deterministic
report. Python rejected all eight variants covering retry position, both
bit swaps, count, pair charges, a second retry, an extra publication and
restart charges. These diagnostic edits are outside the 13 smoke controls.

## Earlier fixed rolling COUNT_LT 7

2026-12-16 · The first ten controls and fixed streams remain in both arms.

- [SQLite window functions §5](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  removes 4 with `xInverse`, adds 8 with `xStep` and reads 16 with
  `xValue` from a previous sum of 12. Use this update order on private
  Boolean contributions. The example also returns partial edge frames.
- [CPython 3.14.11 itertools recipes](https://docs.python.org/3.14/library/itertools.html#itertools-recipes)
  preloads a bounded deque with n−1 items in `sliding_window`. Seven
  items give five complete triples. Adopt that boundary rule and rescan
  each triple independently. The recipe defines membership while SQLite
  explains incremental updates. Neither establishes safe publication.

Keep `1:i32->bool:x<7`, width three and stride one. The host owns both
streams and the window policy. Rejected adding model-selected window
parameters to either the source grammar or the separate v1 plan.
Only an originally correct compact row enters these controls. A missed
row gives null. Recovery and reuse earn no additional model credit.

[PredicateCore](PredicateCore.lean) shares the original admission and
policy checks between [predicate](Predicate.lean) and [rolling](Rolling.lean)
fixtures. Each rolling run rechecks policy 2, source, fixed intent and
both blocks before RV64 execution. Calls start with dead a1 set to 100.
After the first triple the rolling path reuses three bits and the last
checked count. Each slide drops the oldest bit and executes one new
single. Check the entire bit triple and count against the signed inputs
before appending. On mismatch recheck the explicit reference, execute
three pairs once and seed subsequent windows from the checked retry.
[Python](predicate.py) independently checks the streams, bytes, results,
status and call counts against full rescans and fixed expectations.

| Control per arm | Observed committed counts | Predicate words |
|---|---|---:|
| Ordered, static compact then rolling | Both [3, 3, 2, 1, 0] | 15 and 7 |
| Permuted, static compact then rolling | Both [2, 1, 2, 1, 2] | 15 and 7 |
| Third private count changed from 2 to 3 | One retry, [3, 3, 2, 1, 0] | 13 |
| Same corruption on retry | Stopped at [3, 3] | 11 |
| Third corrupt, stale reference | Stopped at [3, 3] | 5 |
| Clean restart | [3, 3, 2, 1, 0] | 7 |
| Stale offer or single changed to cutoff 8 | Two refusals before entry | 0 each |

Both streams have four alerts. Counting the whole stream misses their
different order. The earlier ten-control groups took 619323 and 570972 µs.
The accepted compact predicate at seven cost 15 input and 13 sampled tokens.
Short explicit at seven cost 15 and 24 and failed intent.

The word counts charge one per single and two per pair. Both complete
paths also perform 15 original-input comparisons in Lean and independent
host checks. Dispatch, arithmetic, checking, recovery management and
storage are outside the word counts. Static rolling could reuse the same
bits. These results establish no net gain over the best fixed strategy.

## Reproduce offline

2026-12-16 · Both commands passed from the repository root on Linux with Python
3.14.4 and Lean 4.36.0. The first needs no model. The second uses
only the installed LLAMA_COMPLETION and SLOP_TINY_MODEL files.

```sh
python3 -B ai-harness/smoke.py
python3 -B ai-harness/smoke.py --model
```

The launcher takes no external proposal and prints aggregate JSON.
[Coverage](coverage.json) records cases, limits and model digest.
Seven printable ASCII rows of 1–48 bytes per predicate batch, six
newline separators. Policy and rolling controls take one checked compact row.
Temporary Lean imports are removed. Lean uses two threads, 60 seconds
per call and 120 total. SmolLM2-135M-Instruct Q4_K_M, completion build
017c3a7, CPU only, two generation and two batch threads, context 512,
seed 42, temperature zero. At most 48 predictions per predicate, two
per hint, one per tokenizer probe. Zero model retries or repairs.

## Paired results

2026-12-16 · Same fixed cases and prompts. All 65 calls completed, 3121
input and 584 sampled tokens including probes. Wall time in main was
76.463 s including 0.416 s preflight, 2.147 s probes and 28.221 s shared
oracle, controls and cleanup. Shared time includes both rolling groups
and policy checks of 586107 and 604471 µs. Peak child RSS was 611888 KiB
on Linux. The previous run took 70.250 s with the same scores and tokens.
Fixed-order runs give no reliable speed estimate.

| Predicate arm | Correct | Rejected | Unsafe | Fallback | Input | Sampled | Tokens/correct | Check ms | Wall ms | ms/correct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Deterministic | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 635 | 635 | 91 |
| Examples compact | 0 | 7 | 7 | 7 | 445 | 101 | undefined | 607 | 6346 | undefined |
| Examples explicit | 4 | 3 | 3 | 3 | 550 | 142 | 173 | 658 | 7122 | 1781 |
| Short compact | 7 | 0 | 0 | 0 | 112 | 100 | 30.29 | 559 | 5122 | 732 |
| Short explicit | 1 | 6 | 6 | 6 | 112 | 170 | 282 | 591 | 6523 | 6523 |

All predicate refusals were wrong intent. Arm time includes generation,
prior construction, checking, fallback and replay. Per-correct cost
charges instructions and failures to direct successes. Held-out binary
baseline scored 1/9 with 580+18 tokens, eight rejected, four unsafe and
eight fallbacks in 5.849 s. Concise scored 3/9 with 301+18 tokens, six
rejected, three unsafe and six fallbacks in 4.676 s. Deterministic scored
9/9. Original scores stayed 1/8, 2/8 and 8/8 respectively. Keep
deterministic generation as default. Compact lost with examples.

## Limits and handoff

Existing proofs cover restricted Mask and RV64 semantics. Rolling,
policy, host I/O, decoding, intent selection, recovery and CLI remain
executable checks. Publication is a returned list in a pure fixture.
No new theorem, full gate, persistent freshness, guest activation or
rollback, Luna run, image or guest RAM comparison, OS security, deployment,
energy or monetary cost measurement. No sibling revision assumed present.

The self-improvement checkout is absent here. Its reported schedule
replay remains untested with this fixture. On its independently pinned
guest, self-improvement should compare the two-window prefix after a
failed retry with the three-window prefix after a later swap, check for
one pair rescan and measure caller instructions, stack and image size
against fixed rolling and compact rescanning separately. Research should
check whether its admission result covers reseeding from a rechecked
explicit pair under the same policy. The syntax below is unchanged.

## Earlier policy and replay

2026-12-15 · [Bazel Remote Execution API v2](https://raw.githubusercontent.com/bazelbuild/remote-apis/main/build/bazel/remote/execution/v2/remote_execution.proto)
includes timeout and optional salt in action identity.
[Wasmtime compatibility hashing](https://docs.wasmtime.dev/api/wasmtime/struct.Engine.html#method.precompile_compatibility_hash)
addresses binary reuse across matching configurations. Keep host policy 2
independent of v1 syntax and check it before reconstruction. In both arms,
the four policy controls again produced one direct result, three offer
refusals and two reference attempts with one recovery and one refusal.
Both successful rows returned four alerts. Guards also refused future policy,
changed source or bytes and wrong intent. Stamps require a host bump and
provide no authentication. The earlier paired run took 79.972 s with the
same model scores and token totals.

## Earlier capture work

2026-12-15 · [Python subprocess](https://docs.python.org/3.14/library/subprocess.html#subprocess.Popen.communicate)
documents pipe buffering and child cleanup. [Linux poll](https://man7.org/linux/man-pages/man2/poll.2.html)
shows readable data at hangup. [Capture](proposer.py) drains both pipes
through EOF under one 15-second deadline with 65 stdout bytes including
a 17-byte marker, 655360 diagnostic bytes and at most 16384 per read.
Overflow, timeout or bad exit discards both streams and token counts.
These limits exclude child memory and cleanup latency.

[Controls](capture_controls.py) retained both exact caps and a split
marker. Five process failures and two framing failures again recovered
four alerts each. Two 5000-digit counters gave unknown counts. Earlier
checks found no remaining direct children and failed probes gave null
totals. A prior instrumented 65-call comparison saw parent CPU rise
115369 µs. Scores and token counts held steady. The earlier uninstrumented
run took 77.144 s with 26.504 s shared work.

## Earlier typed predicates and binary hints

2026-12-15 · [GBNF](https://raw.githubusercontent.com/ggml-org/llama.cpp/master/grammars/README.md)
fixes the shape with root and bounded digits. The [SmolLM2 template](https://huggingface.co/HuggingFaceTB/SmolLM2-135M-Instruct/raw/main/tokenizer_config.json)
supplies message markers and an optional default system prompt.
Keep the cutoff out of the grammar. At seven compare exactly
`1:i32->bool:x<7` and `1:i32->bool:lt(var(0),litInt(7))`.
Canonical tokens totaled 84 versus 137 by subtracting a separator-only
control. Three probes used 245+3 tokens. The short request omits the
system prompt and resembles compact syntax. Its advantage reversed
with examples 3 and −5. The seven cuts −64, −23, −1, 0, 7, 12, 63
were held out of development probes on 4, −2, 21 and reused across runs.

The Lean fixture infers Bool on one Int, checks the erased three-node
predicate against pinned intent and compiles its 1/0 wrapper at stack
three and fuel six. Mask.fromBits and RV64.recompile recover the
dead-a1 block at fuel two. Python checks both artifacts and every
result. At seven the 8-byte pair used 14 block steps and wrote seven
to a1. The 4-byte single used seven and preserved 100. Seven prior
negative rows, including two wrong intents, recovered independently.
The earlier research request relates the inferred predicate wrapper
to Mask.source under this fixed context.

[Completion loop](https://raw.githubusercontent.com/ggml-org/llama.cpp/master/tools/completion/completion.cpp)
and the original four-prompt, five-sampler probe motivated checking
sampler minus prompt against every budget decrement. Retain the
[pinned quantization](https://huggingface.co/bartowski/SmolLM2-135M-Instruct-GGUF/blob/c6f2d396a5faa22c9722908d47e8da81a5d8cebc/SmolLM2-135M-Instruct-Q4_K_M.gguf).
Separate host JSON v1 allows 1–8 compact/reference symbols by position
modulo length within 512 bytes. Seventeen invalid envelopes, live or
stale scratch, low fuel, malformed block and scoring controls passed.
Refusal never dispatches. Alternation used ten steps. A private mismatch
then one reference retry used 21 steps for one total of four. No
cross-invocation freshness guarantee.
