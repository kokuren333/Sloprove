# Prove Wasm zero elision bounds from encoded memory minima

2026-12-16 · [Proofs](WasmFrame.lean) · [Controls](wasm_test.py) ·
[CLI and reproduction](WASM.md) · [Coverage and pins](coverage.json)

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
published handoffs and supervisor contract. Independently checked these
primary sources before editing.

- [Core 3.0 binary modules](https://webassembly.github.io/spec/core/binary/modules.html#binary-importsec)
  and [binary types](https://webassembly.github.io/spec/core/binary/types.html#binary-limits)
  (2026-12-11) encode section 2 as a vector of two names and an external
  type per entry. Tag 02 selects memory. Flag 01 gives i32 addressing
  with minimum then maximum. Follow section, vector and name lengths.
  A descriptor search would accept the same four bytes in a function name.
- [Bytecode Alliance wasmparser MemoryType::from_reader](https://raw.githubusercontent.com/bytecodealliance/wasm-tools/main/crates/wasmparser/src/readers/core/memories.rs)
  (main, lines 19–55) handles maximum, shared, memory64 and custom page
  size as distinct flag bits. [MemoryType](https://docs.rs/wasmparser/latest/wasmparser/struct.MemoryType.html)
  documents 65,536 bytes by default. The implementation accommodates
  extensions beyond the two Core encodings we use. Accept only flags
  0 and 1 and derive bytes from the minimum. Neither source establishes
  the initial contents of a host import.

**Watris still saves 279 bytes.** The seventh import ends in
`02 01 01 01` at [128,132). Lean read one page and data start 2391
in both streams. The 2,987-byte original yielded the exact 2,708-byte
pilot, 272 bytes smaller than normal and **9 bytes larger** than
Binaryen with zero-filled memory. All 12 fixture checksums matched.
[Build notes](WASM.md#reproduction-and-comparison) record tool versions,
upstream revisions, commands and compiler provenance limits.

- `lean -DwarningAsError=true runtime/WasmFrame.lean` passed.
  `checked_initialization` connects the bounded decoder on both streams
  to `checked_frame` and `checked_byte`. Every write fits the decoded
  minimum. Ordered byte overlays agree given initial zeroes on the cut.
  `zero_minimum_refused` excludes every proposed limit for a decoded
  zero minimum. The CLI reports `checks.lean_min_bytes` only on a cut.
- `python3 -B runtime/smoke.py --wasm` passed with and without fixtures.
  Ten synthetic pairs failed direct Lean checks, including an engine-valid
  minimum-zero maximum-one module with a claimed 65,536-byte limit,
  truncated and extra bytes, unsupported flags, duplicate memory, a name
  decoy and a cut inside a custom payload. Changing only byte 130 to zero
  in both pinned streams also failed with the original claim. Neither
  mutation was instantiated. The positive boundary case combined 65,536
  input bytes, 32 sections, 256 imports, five-byte indices and 65,536
  pages without allocating guest memory.
- All seven pinned modules round-tripped. Four builds matched at 260
  checkpoints with 9,245 calls per build. Final schedules differed at
  68 bytes inside the cut. Seeding byte 6800 with 255 gave 0 on the
  original and 255 on the checked output. LLVM fib2 O2, Oz and Binaryen
  remained 184, 164 and 176 bytes with no eligible data and 57 correct
  results. These runs are bounded observations. Lean does not prove
  standard decoder correspondence, host freshness, CLI, engine behavior,
  complete execution or performance. Full verification remains external.

**Next for Research.** The published framing handoff at `0e06ba1` is
a separate reference. Prove that its section-2 slice and first data
offset agree with the memory walk for the common canonical subset,
including a two-byte section size. Then carry the decoded minimum into
the initialization theorem. No sibling code was imported.

## Earlier Watris frame and replay

2026-12-16. [Core data counts](https://webassembly.github.io/spec/core/binary/modules.html)
and [Binaryen MemoryPacking](https://raw.githubusercontent.com/WebAssembly/binaryen/main/src/passes/MemoryPacking.cpp)
motivated engine validation, refusal of data counts and preservation
of preceding records. Index 2 wrote 272 zeroes at [6800,7072).
Writes (6560,169) and (6736,56) and the 75-byte suffix survived.
The earlier proofs assumed a frame and byte limit. The focused checks
covered 24 malformed or unsupported layouts, truncations, overlaps,
dirty endpoints, consumers, opaque immediates, length changes and
exclusive output. The earlier runtime suite including RV64 passed.

## Earlier Max8 recovery after a refused request

2026-12-16. **Shared result.** On both targets all three strategies
returned [8,8,5,9,8] on public max8-v1. On the new public
`boundary-recovery` fixture they refused start 8193 and matched the
control on all eight accepted steps. Both cache strategies detected
the subsequent edit and replaced winner 8195 with 8193. All accepted
maxima stayed at i32 max. The fixture reports `sloprove-bench-v1`,
`correct=true` and empty metrics. **Keep full recomputation** on the
frozen comparison panel. The causal loss remains 409,686 guest
instructions across the six held-out input profiles.

[Run and limits](README.md#replay-signed-max8-on-the-host-and-rv64)
· [Inputs](coverage.json) · [C replay](max8_replay.c)
· [Python oracle](max8_test.py)

Reviewed the preliminary comparison, local research and published
handoffs. Independently checked these primary sources before editing.

- [SQLite window functions §5](https://www.sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  keeps aggregate context through `xValue`. Its sumint example removes
  4 via `xInverse`, adds 8 via `xStep` and observes 16. That sequence
  removes the oldest row. It leaves refusal and reverse motion open.
  Check continuity by replaying the accepted calls with the refusal omitted.
- [Bottleneck 1.3.7.post0.dev7 move_argmax](https://bottleneck.readthedocs.io/en/latest/bottleneck.move.html#bottleneck.move.move_argmax)
  selects the rightmost tie. A descending pair gives offset one from
  the right edge. This specifies the observable winner, `start + 7 - offset`,
  but its float64 output does not expose the stored i32 samples.
  Independently maximize signed value then absolute index in Python
  and compare all eight active physical slots.

Keep policy v1 and both frozen panels unchanged. Reject a maximum-only
check because the edit removes a tied winner. Vary origins over
[8188,8200), ending every slice at 8200. At step 5 only seven samples
remain. Check refusal, sentinel 42, previous start 8192 for both cache
strategies, valid snapshots, winner 8195 and the pending causal cache
decision. Publish null for the refused maximum and rightmost position.
Before step 6, lower position 8195 to i32 min and reverse to 8191.
Fixed cache finishes changed, hit, hit. Causal finishes changed, full,
cold. The control skips step 5 and otherwise uses identical inputs.
C checks each extreme before packing the stream and active ring into
separate bit masks to fit the existing UART budget.

- `python3 -B runtime/max8_test.py` passed 48 host rows. GCC 15.2.0
  with `-O2 -fsanitize=undefined,bounds -fno-sanitize-recover=all`
  also passed. Separate negative checks rejected 52 single-field
  changes across causal refusal, recovery, control and reverse-overlap
  records. Flipping each physical slot bit separately across all 53
  active fixture records produced 424 rejections.
- `python3 -B runtime/smoke.py --max8` passed 96 JSON rows and two
  identical cold boots including signed probes, checksum 4320 and PASS.
  Clang 21.1.8 `-Os`, LLD 23.1.1, QEMU 10.2.1 and Python 3.14.4.
  Image 11,096 bytes, reservation 16,320 of 16,384 including 4,096
  stack, UART 7,867 of 8,192 per boot. Recomputed all 36 measured
  margins. Execution and checked totals by split and strategy matched
  the tables below. The new case runs outside both measured traversals.
- `python3 -B runtime/smoke.py` passed the complete runtime suite,
  including linked entries, monitor, scheduler, stack observations,
  refusal, rollback and replay channels. The repository gate remains
  with the supervisor.

Public synthetic tests only. No new holdout, program, hardware result,
Max8 stack depth observation or Lean proof of this replay or its costs.
The published Research point-write evidence is separate from this checkout.
**Next for Research.** Prove that inserting a refused slice preserves
output, snapshot and accepted-start history through a following point
write and reverse step, including the next causal choice. Use this
paired fixture as a regression case.

## Earlier mutable Max8 reversals

2026-12-16. [PostgreSQL 18 moving aggregates](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
requires exact removal or fallback on a null inverse result.
Combined with Bottleneck's rightmost convention above, this motivated
checking both intersection bounds and replacing a changed snapshot.
All 48 steps per target passed. On `reverse-repeat`, removing the tie
at 8 moved the winner to 4. On `reverse-overlap`, promoting position
2 preserved winner 8 but both cache strategies detected the edit.
The last move from 4 to 0 excluded 8. The earlier 45 host and 90
combined rows, suite and 18 field mutations passed. Image 10,652,
reservation 15,872 and UART 6,892 bytes. The earlier proof request
covered a cold restart after causal bypass on reversal.

## Earlier frozen mutable Max8 replay

2026-12-16. Reviewed the preliminary comparison and published lane notes.
Independently checked both primary sources before editing.

**Shared result. Keep full recomputation on this panel.** The frozen
causal selector used 1,758,223 RV64 QEMU guest instructions over 6,150
held-out windows. It lost to full by 409,686 (+30.4%) and beat fixed
cache by 224,442. Full won every profile. All three returned
**[8,8,5,9,8]** at starts [0,1,3,11,12] on public max8-v1 on both targets.
The published Research and Product fixture results agree. The published
Self-improvement comparison uses modeled events and separate inputs.
No sibling implementation is imported or scored here.

[Sample command and output](README.md#replay-signed-max8-on-the-host-and-rv64)
· [C replay](max8_replay.c) · [Python oracle](max8_test.py)

- [NumPy 2.5 sliding_window_view](https://numpy.org/doc/stable/reference/generated/numpy.lib.stride_tricks.sliding_window_view.html)
  steps between windows with `v[::2]`. Stepping along the last axis
  skips samples inside each window. Its writable example changes both
  `v[0,1]` and `v[1,0]` with one write. Advance the start and snapshot
  eight contiguous values before later edits can change the comparison.
- [CPython 3.14.11 reproducibility](https://docs.python.org/3.14/library/random.html#notes-on-reproducibility)
  promises the same `random()` sequence with a compatible seeder.
  Other sampling algorithms can change. Convert six draws explicitly
  to unsigned seeds. NumPy informs the oracle and Python the input
  identity. Neither establishes independence or deployment performance.

Freeze policy v1 and both fixed implementations in [max8.h](max8.h).
Pin six [input hashes and limits](coverage.json) before evaluation.
Reject retuning on these inputs, which would consume the holdout.

## Frozen synthetic inputs

Each profile starts at zero, then takes 1,024 steps. Mixed profiles
alternate runs of +1 then +8. The heldout-input-v1 seeds come from
successive `int(rng.random() * 2**32)` draws with `Random(20261216)`
in table order. Each incoming value uses xorshift32 left 13, right 17,
left 5, taking the upper 31 bits minus 2³⁰. After a +1 step at positive
window number i divisible by five, write i32 max for odd i or min for
even i at offset i mod 7. Flip to the opposite extreme if equal.
Stride eight is the disjoint control.

The C source slides eight samples independently of the candidate cache.
Python edits an 8,200-sample array and compares copied windows.
Of 612 edits, 238 preserved the current maximum across the write.
Fixed cache detected 519 changed overlaps. On the other 93 edits the
winner had already expired, which forces a full replacement first.
Causal detected 408 changes, with 1,594 hits and 1,170 switches.
Alternation made all 512 causal cache calls cold. With stride eight,
even zero switches cost 15,375 instructions over full.

## Guest instructions per complete traversal

The difference is causal minus the cheaper complete fixed traversal
for that split and profile. No crossover at the tested block lengths.

| Held-out strides | Full | Cached | Causal | Cached changed | Causal changed | Difference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 199096 | 314452 | 324501 | 173 | 173 | +125405 |
| 8 | 244307 | 339948 | 259682 | 0 | 0 | +15375 |
| Alternating | 226261 | 332381 | 286360 | 87 | 0 | +60099 |
| Blocks 8 | 226289 | 331821 | 294169 | 84 | 63 | +67880 |
| Blocks 64 | 226289 | 332147 | 296741 | 90 | 87 | +70452 |
| Blocks 512 | 226295 | 331916 | 296770 | 85 | 85 | +70475 |

| Six profiles per split in one boot | Full | Cached | Causal |
| --- | ---: | ---: | ---: |
| Held-out execution | 1348537 | 1982665 | 1758223 |
| Separate held-out checked replay | 2376942 | 3736770 | 3149006 |
| Held-out both traversals | 3725479 | 5719435 | 4907229 |
| Public development execution | 759334 | 1369340 | 1150247 |
| Separate development checked replay | 1788410 | 3124116 | 2541701 |

Clang 21.1.8 `-Os`, LLD 23.1.1, QEMU 10.2.1 virt, one RV64IM Zicsr
TCG hart, icount shift 0, 32 MiB, no BIOS or NIC. The guest image
used 9,692 bytes and reserved 14,912 of 16,384 including 4,096 stack.
Max8 stack depth was not sampled.

Each rdinstret execution interval includes cold reset, starts, slice
selection, on-demand generation and edits, bounds, cache lookup and
maintenance, decisions, switching, fallback and ordered result and
path digest storage. Checked replay includes its own execution, input
checksum, event counts, independent reverse scan and snapshot checks
per window. The execution digest must match that replay. Excludes
public period setup, edge cases, boot, UART, builds, Lean emission
and host checks. No training or tuning. Wall time and pipeline costs
outside these intervals were not measured.

## Tests and handoff

- `python3 -B runtime/max8_test.py` passed 39 host records.
  GCC 15.2.0 at `-O2 -fsanitize=undefined,bounds -fno-sanitize-recover=all`
  passed too. Five individually modified records were refused after
  changing the seed, input digest, expiration count, change count or
  result digest.
- `python3 -B runtime/smoke.py --max8` passed host checks before
  guest execution and two identical cold boots including signed probes,
  checksum 4320 and PASS. Parsed all 78 JSON records and recomputed all
  36 measured margins. Python 3.14.4 checked pinned SHA-256 hashes of
  ordered little-endian i32 starts and windows. Both targets matched
  the oracle's 32-bit input and result/path digests and exact counts.
  The 32-bit checks can collide.
- `python3 -B runtime/smoke.py` passed including the previous monitor,
  linked entry, schedule, stack, refusal, rollback and replay checks.

This public synthetic split was held out of strategy design only.
Future tuning needs fresh inputs. No program or target holdout, physical
hardware result, external benchmark score or Lean proof of Max8, the
launcher or costs. The existing mask proofs and admission rules are
unchanged. The repository gate remains with the supervisor.

**Next for Research.** Extend the published signed reduction work to
two slices with arbitrary valid starts and edits. Prove that a surviving
rightmost winner plus equal intersection and the incoming interval
recovers both fresh maximum and rightmost absolute index, including
backward ties. Cover whole snapshot replacement on mismatch even when
the maximum stays equal and unchanged state on refusal.

## Earlier signed Max8 development replay

2026-12-16. [PostgreSQL 18 inverse aggregates](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
motivated exact fallback and [Bottleneck move_argmax](https://bottleneck.readthedocs.io/en/latest/reference.html#bottleneck.move_argmax)
the rightmost tie. The eight-slot cache checks all retained samples
when the winner survives. A scalar alone misses a promoted nonwinner.
Causal starts full, tries cache after a completed +1 and discards
eligibility on bypass. Retained 17 displacements, 64 individual edits,
17 unchanged controls, reverse ties, signed extremes, eight divergent
prefix pairs and 11 invalid ranges per strategy.

The original 42-record replay used the public period
`j=i%256, x[i]=(j*j+17*j+3)%53-26`. Execution totals were 654826 full,
1264832 cached and 1045739 causal. Both traversals totaled 2053739,
3999451 and 3197943. The old image reserved 14304 bytes. Current public
execution adds 17418 instructions per traversal for the shared input
driver. Checked replay now also hashes inputs. Compare within one image.

## Prior final queue B refusal

2026-12-16. [SQLite testing §§3.3–3.4](https://www.sqlite.org/testing.html)
and [Linux 7.0 fail-nth](https://docs.kernel.org/7.0/fault-injection/fault-injection.html#proc-entries)
motivated checking retry damage and actual fault delivery separately.
Suite-only TEST_FAULT_B preserves ordinary A keys and budgets.
[Schedule.final_b_retry_scores](Schedule.lean) assumes (16,15) cursors
and supplied scores. A second miss holds both scores and B's last
credit at 31 commits. Success gives 32 and selects both pending scores.
The requested fixed-buffer prefix proof remains open.

The suite passed with four expected double failures, 14 traced boots
and nine edited learned records refused. Separate `--replay` cost 61187.
At B the private 6 → 7 recovered once to 6 and 12 events. Learning
changed (0,15) to (7,8). A retry 6 → 4 stopped with 11 events, learning
(0,15) or fixed (0,0). All 97 log bytes matched, including A's 0P3,
the prefix through 0o6, old 0p3 and NUL. The ordinary A sample
`my pz` also passed. See [B test](README.md#check-bs-last-credit-after-a-finishes).

| B fixture | Setup | Mixed | Changed | Total | Observed stack B |
| --- | ---: | ---: | ---: | ---: | ---: |
| Clean me pe | 821 | 7011 | 7235 | 15067 | unmeasured |
| Clean my py | 1444 | 7060 | 7371 | 15875 | unmeasured |
| Recovered me p4 | 821 | 7011 | 7292 | 15124 | 592 |
| Recovered my pz | 1444 | 7060 | 7414 | 15918 | 592 |
| Refused me p4 | 821 | 7167 | 7319 | 15307 | 624 |
| Refused my pz | 1444 | 7216 | 7433 | 16093 | 624 |

Fixed e beat o by one instruction and learning by 794 on recovery.
The ordinary A result also remained 15176 versus 15970. Compare
within each build. Even clean B controls cost 52 fewer than their A
counterparts. Selecting and recovering the B error added 57 for e
and 43 for y. Counts include command handling, checks, dispatch, reuse
and recovery. Refusal includes diagnostics through detection and omits
the last publication. Excluded boot, UART waits, reporting, quit and
halt. Each B boot probe cost another 380.

| B image | Pair | Single | Image B | BSS B | Reserved B | Free B |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Single fault | 0x800025b8 | 0x800025c4 | 11624 | 256 | 15984 | 400 |
| Double fault | 0x80002994 | 0x800029a0 | 11927 | 272 | 16304 | 80 |

QEMU 10.2.1, one TCG hart, 32 MiB RAM, no BIOS or NIC. Reservations
include padding and 4096 stack bytes. Filtered traces left 3504 and
3472 stack bytes respectively. See [coverage](coverage.json). C control
flow, cache and log writes, register discipline, loader, linked calls,
counters and QEMU remain assumptions or observations. Volatile snapshot
before halt only. No proof of restart, worst-case stack, speed, security
or device behavior. No model trial or full repository gate in this lane.

**Next for research.** Relate the abstract interleaved prefix to a
fixed 97-byte buffer initially holding the prior run. Prove each
accepted triple replaces exactly three bytes and refusal at slot 32
preserves the first 31 records, prior last triple and NUL.

## Prior shared stack across cold replays

2026-12-16. [QEMU system invocation](https://www.qemu.org/docs/master/system/invocation.html),
[RISC-V psABI v1.0 §2.1](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-procedure-calling-convention.html)
and [ADDI encoding](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
informed [filtered register observation](stack_test.py). A full linked
trace exceeded 12 s. Sample each stack adjustment and successor for
16-byte alignment and signed delta within the linked stack, with 4 MiB
of debug output per boot. Avoided guest stack painting. The initial ten
boots matched untraced UART and status. Nine invalid traces failed,
and the duplicate control passed. A missing balanced call can escape.

| Cold path | Minimum sp | Depth B | Remaining B | Adjustments | Untraced instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Small | 0x80001ba0 | 160 | 3936 | 59 | 66504 base, 59380 hot, 64283 rollback, 58314 fixed |
| Monitor replay | 0x80003c90 | 480 | 3616 | 233 | 61187 |
| Scratch refusal and undo | 0x80003cc0 | 480 | 3616 | 219 | 119126 |
| Fixed le l4 le | 0x80003c20 | 592 | 3504 | 221 | 22919 |
| Adaptive lr l6 lr | 0x80003b40 | 816 | 3280 | 257 | 26452 |
| Fixed me p4 | 0x80003c20 | 592 | 3504 | 171 | 15176 |
| Learned my pz | 0x80003c20 | 592 | 3504 | 197 | 15970 |
| Ordinary g4 with ROLL enabled | 0x80003c20 | 592 | 3504 | 157 | 8883 |
| Retry fault g4 | 0x80003d40 | 640 | 3456 | 180 | 8016 through mismatch |
| Retry fault my pz | 0x80003d40 | 640 | 3456 | 216 | 15244 through mismatch |

Stack observation includes boot and output. Console instruction totals
include setup, dispatch, checks, reuse, publication and applicable recovery,
excluding boot, UART waits, formatting and quit. Small counts cover the
individual job runs. On the same yield schedule and middle P fault,
adaptive r used 224 more stack bytes and 3533 more instructions than
fixed e. The extension disabled, failed a trial and restored inside
dispatch boundaries for 106, 335 and 413 instructions per replay.
The fixed control needs none of those changes. The learned two-replay
sequence tied fixed e on stack and lost on instructions.

| Image | Pair | Single | Bytes | BSS | Reserved | Free of 16384 | Probe instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Small | 0x80000b08 | 0x80000b14 | 3072 | 64 | 7232 | 9152 | 382 |
| Console | 0x800025c0 | 0x800025cc | 11632 | 256 | 15984 | 400 | 380 |
| Scratch fault | 0x800025f4 | 0x80002600 | 11680 | 256 | 16032 | 352 | 381 |
| Retry fault | 0x800029a0 | 0x800029ac | 11943 | 272 | 16320 | 64 | 380 |

The previous self-improvement handoff requested stack and instruction
costs for these same mixed and phased controls.

## Prior learned retry and current cost controls

2026-12-16. [Zephyr Settings](https://docs.zephyrproject.org/latest/services/storage/settings/index.html)
and [SQLite savepoints](https://www.sqlite.org/lang_savepoint.html)
informed checking completed windows separately from pending scores.
`Schedule.final_retry_scores` covers the abstract completion rule.
Training retained (0,15). Ordinary P recovered 3 after a private 2
and finished with 32 publications, 12 events and (7,8). The diagnostic
changed the retry to 1, halted through O with 27 publications, seven
events and (0,15), and retained five prior triples plus NUL after
the 81-byte prefix. Both cursors, caches and credits matched.
Three score edits and an early P write failed. The next ordinary
boot matched the first. The request for a two-job prefix proof
through final refusal remains open.

| Ordinary keys | Setup | Mixed | Changed | Total | With cold probe |
| --- | ---: | ---: | ---: | ---: | ---: |
| me pe | 821 | 7037 | 7261 | 15119 | 15499 |
| my py | 1444 | 7086 | 7397 | 15927 | 16307 |
| me p4 | 821 | 7037 | 7318 | 15176 | 15556 |
| my pz | 1444 | 7086 | 7440 | 15970 | 16350 |

Fixed e won the P fault comparison by one instruction over o and
794 over learning. Other fixed totals were f 15574, a 15261, b 15789,
i 15472, k 16364 and v 15543. All used the same monitor. Only learning
needs ROLL setup. Relative to clean keys, selecting the fault and
recovering cost 57 for e and 43 for y. Counts include command handling,
checks, dispatch, reuse, retry and publication. Diagnostic `my pz`
used 1444 + 7236 + 6564 = 15244 through detection, plus 380 for the
probe. It includes instrumentation and omits the dump, halt and five
uncompleted windows. All intervals exclude other boot work, UART waits,
reply formatting and quit. No physical speed inference.

## Prior fixed retry check

2026-12-15. [SQLite testing §§3.3–3.4](https://www.sqlite.org/testing.html)
and [Linux fail-nth](https://docs.kernel.org/5.15/fault-injection/fault-injection.html)
informed injecting and observing both faults. The fixed `g4` control
still recovered 6 after a private 7. A second flip gave 4 and halted
with 27 commits, seven events, cursors (15,12), starts (28,22), counts
(6,6), double masks (32766,4094) and 16 untouched zero bytes. Nine
edited records were previously refused. Ordinary setup plus work
remained 8883. The diagnostic used 6572 through mismatch after setup,
previously 6573 with 16208 bytes reserved. Full recomputation still
beat fixed e on g with the P fault, 7293 versus 7439. The earlier
self-improvement request covered slot and credit checks on refusal.

## Prior replay authority checks

2026-12-15. [Python 3.14 subprocess](https://docs.python.org/3.14/library/subprocess.html)
and [QEMU 10.2.1 character devices](https://raw.githubusercontent.com/qemu/qemu/v10.2.1/qemu-options.hx)
informed [the direct launch observer](replay_test.py). Only the exact
`COUNT_LT 7` body within 32 ASCII bytes passes. Cutoff 6 and a newline
with keys failed at emission before guest build. Default, explicit and
explicit with stdin keys matched ELF hashes and replay output. The same
keys on the console inserted one disabled fixed run costing 58559 with
zero events. Undo cost 498, a second undo failed at 59, then fixed work
saw 12 events. Both runs committed 32 batches with checksum 4320.
The replay cost 2243 for controls plus 58944 for work. The longer
lifecycle cost 543057 versus 533466 with 2184 controls each. The observer
cannot authenticate stdin, descendants or updates. The product lane
can compare accepted artifacts while holding the operator script fixed.

## Prior signed register probes

2026-12-15. [RISC-V psABI 1.0 §2.1.1](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-procedure-calling-convention.html)
and [RV64I 2.1](https://docs.riscv.org/reference/isa/v20240411/unpriv/rv64.html)
informed two-long returns and the SEXT.W input check. `probe_registers`
covers signed i32 at fresh entry. The pair changes a1 from 101 to 7
and the single preserves −103. Seven inputs per form gave four alerts
each. Both probes observe live scratch and stay outside shortening.
The upper-word mismatch on re-enable failed at 157 instructions,
preserving (0,1,1). Restore took 506. Prior one-time inspection
confirmed the wrapper targets. The added probes grew the regular images
by 717 and 574 bytes and raised the eight-command total from 60038 to
61187. Static probe and nested wrapper frames were 80 and 16 bytes.

## Prior offline binding

2026-12-15. [llvm-nm](https://llvm.org/docs/CommandGuide/llvm-nm.html)
locates the unique text symbols. [QEMU 10.2.1 ELF loading](https://raw.githubusercontent.com/qemu/qemu/v10.2.1/include/hw/elf_ops.h.inc)
motivated checking the executable load bytes as well as flat offsets.
An exchanged symbol pair escaped occurrence counts. A damaged ELF
return escaped the flat check. Both now fail before boot. The original
images used 2355 and 11058 bytes, reserving 6528 and 15424.
`approved_monitor` pins the six-node AxiomLang expansion and fuel-two
rewrite. A general compact parser and development-side token comparison
remain open. The previous lifecycle cost 541908 versus 532317.

## Prior per job learning

2026-12-15. [PostgreSQL 18 PREPARE](https://www.postgresql.org/docs/18/sql-prepare.html)
and [SQLite automatic indexes](https://www.sqlite.org/optoverview.html#automatic_query_time_indexes)
informed retaining one score byte per job and charging setup at every
prefix. With ROLL 8 active, `y` reuses both strides through score 11
and recomputes beyond it. A cold score is zero. Each score is the
last accepted start minus 15, even when bypassed. The cutoff estimates
a crossover of 11.8 from dense and doubles costs. It reacts one call
late and cannot distinguish jumps from doubles at equal span.
`stride_excess`, `scores_reset`, `learned_checked`, `learned_retry` and
`learned_last` cover the abstract arithmetic, reset and credit rules.
The requested proof connecting interleavings to completed projections
with a final private retry remains open.

Rerunning d → j → g → d with the probe charged 821
for fixed setup, 1444 for learning setup and 93 + 329 + 390 for
learning reset before g. Inject a P error on the last g for all.
Each run has 32 records, 12 events and a maximum gap of two.

| Policy | 4,4,4,4 | 16,16,64,16 |
| --- | ---: | ---: |
| Full f | 115342 | 806062 |
| Adjacent A a or B b | 114422 | 813086 |
| Adjacent both i | 113470 | 819886 |
| Both strides A o | 113590 | 802654 |
| Both strides B v | 113588 | 802652 |
| Both strides both e | 111838 | 799054 |
| Ordered bytes k | 121598 | 859406 |
| Learned y | 113901 | 796221 |

Short phases lost 2063 with no winning prefix. Long doubles saved
2833 against the best whole fixed policy. Learning trailed by 64 at
53 invocations and led by 31 at 54, staying ahead through 112.
Previously the loss was 2059 and savings 2837. Warm doubles cost
7287 versus 7382 for e and 7236 for full. Returning
to dense cost 6991 then 6445 versus 6404 for e. Earlier static stack
frames measured 160 bytes for kernel, 432 for run_queues and 224 for
change. These results apply only to the pinned workload.

## Earlier results retained

2026-12-15. [SQLite inverse callbacks](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
and [Linux circular buffers](https://docs.kernel.org/5.18/core-api/circular-buffers.html)
informed ordered byte updates. `packed_spec`, `push_exact`,
`push_block`, `push_two_blocks`, `change_byteOK`, `publish_byteOK`
and `stale_retry` cover encoding, update and recovery. The equal-count
swap 127→223 still led to 111 instead of 63 and one retry at C.
Earlier lifecycle n and r lost 27675 and 26025 to 22506 for e.
The prior run measured 27640 and 26059 versus 22536. The packed signed
comparison proof request remains open.

2026-12-15. [Linux 6.12 livepatch](https://docs.kernel.org/6.12/livepatch/livepatch.html)
and [PostgreSQL window restarts](https://doxygen.postgresql.org/nodeWindowAgg_8c_source.html#l00817)
informed the dispatch yield and independent resets. Cursor pairs were
(8,4), (10,4), (10,6). The original lifecycle r lost 25813 to 22518
for e, with 16048 bytes reserved. The existing count proofs cover
change, publication, undo and fresh sums. The release-to-cursor proof
remains open.

2026-12-15. [pandas 2.2.3 roll_sum](https://raw.githubusercontent.com/pandas-dev/pandas/v2.2.3/pandas/_libs/window/aggregations.pyx)
removes departures before additions. [Spark 3.5.5 sliding frames](https://raw.githubusercontent.com/apache/spark/v3.5.5/sql/core/src/main/scala/org/apache/spark/sql/execution/window/WindowFunctionFrame.scala)
recompute changed buffers. Kept both controls. `slideTwo_exact`,
`slideTwo_blocks`, `reseed_slideTwo` and `last_mismatch` cover stride two
and final retry. The seven-profile r series lost 149813 to 148972 for e,
then 150148 to 149286. The six-profile H series then cost 127211 versus
126583. Fixed e won every p prefix through 16. Full won
g at 7306 versus 7330 for e. Earlier console reservation was 15136.

2026-12-15. [PostgreSQL 18 inverse aggregates](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
and [SQLite window callbacks](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
informed exact subtraction and private observation. `slide_exact` and
`slide_blocks` cover adjacent windows. Suspending after one gap lost
1844 over five profiles. After two gaps w lost 138638 to 137450 over
six, but first led by 25 on p at 13 and saved 157 after 16.

[Zephyr workqueues](https://docs.zephyrproject.org/latest/kernel/services/threads/workqueue.html)
and [Linux 6.17 NAPI](https://docs.kernel.org/6.17/networking/napi.html#datapath-api)
informed FAIR 2. `ordered_once` and `guarded_step` cover per-job
projections and the abstract wait guard. Adaptive scheduling cost
23531 versus 21635 fixed four, previously 23373 versus 21465. Fixed
one and two cost 26643 and 22399. The original P veto still passes.

[Zephyr Settings](https://docs.zephyrproject.org/latest/services/storage/settings/index.html#handlers)
and [MCUboot swaps](https://docs.mcuboot.com/design.html#boot-swap-types)
informed volatile monitor undo. Monitor lifecycle cost 541952
adaptive versus 532362 fixed compact, previously 541988 versus 532390.
Each run retained 32 commits and checksum 4320.
[QEMU virt](https://www.qemu.org/docs/master/system/riscv/virt.html)
and [RISC-V counters](https://docs.riscv.org/reference/isa/v20260120/unpriv/counters.html)
support the offline observations. Small reference, adaptive, veto and
fixed compact stayed at 66504, 59380, 64283 and 58314. Earlier host-only
SmolLM2-135M-Instruct Q4_K_M hints matched 1 of 8 decisions with four
unsafe suggestions and three misses. One Luna COUNT_LT 7 proposal passed
independent intent. No general synthesis conclusion.
