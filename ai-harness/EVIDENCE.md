# Check rolling alert recovery when reordered bits preserve the count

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
