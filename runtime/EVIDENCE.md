# Replay signed Max8 with exact cache checks and causal switching on RV64

2026-12-16. Reviewed the preliminary comparison, supplied sibling reports,
[local research](../spec/RecompileResearch.md) and [RV64 scope](../spec/RecompileRV64.md).
Independently checked both primary references before editing.

- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  requires an inverse transition to reconstruct retained state exactly.
  A null from `minvfunc` requests a full frame recomputation. Invalidate
  on an expired winner or any unequal retained sample, even when the
  resulting maximum would be unchanged.
- [Bottleneck 1.3.7.post0.dev7 move_argmax](https://bottleneck.readthedocs.io/en/latest/reference.html#bottleneck.move_argmax)
  returns the rightmost tie, indexed from zero at the right edge, as
  float64. Keep the rightmost winner as an absolute integer index so
  a backward step cannot promote an equal value on its left. PostgreSQL
  motivates the fallback and Bottleneck the tie rule. Neither addresses
  edits between calls or the RV64 cost of validating eight signed values.

## Shared result

[Run and bounds](README.md#replay-signed-max8-on-the-host-and-rv64) ·
[Machine-readable coverage](coverage.json) · [Replay](max8_replay.c)

`python3 -B runtime/smoke.py --max8` passed. Reference, cached and causal
returned **[8,8,5,9,8]** at starts [0,1,3,11,12] on host and RV64 QEMU.
The 42 JSON lines include these six public fixtures and 18 synthetic
trace records per target. Only guest traces have measured costs.
The research report lists the same maxima. The product report covers
an independent VM and x86-64 route. Neither implementation is imported.

**Keep full recomputation for these traces.** Guest instructions per
1,025-window traversal follow. The last column subtracts the cheaper
whole fixed run from causal. No crossover at the tested block lengths.

| Strides | Full | Cached | Causal | Cached hits | Causal hits | Switches | Difference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 106019 | 213484 | 223530 | 940 | 938 | 1 | +117511 |
| 8 | 106131 | 201968 | 121506 | 0 | 0 | 0 | +15375 |
| Alternating | 110627 | 212378 | 170902 | 470 | 0 | 1023 | +60275 |
| Blocks 8 | 110683 | 212334 | 175686 | 470 | 354 | 128 | +65003 |
| Blocks 64 | 110683 | 212334 | 176960 | 470 | 454 | 16 | +66277 |
| Blocks 512 | 110683 | 212334 | 177155 | 470 | 468 | 2 | +66472 |

Even stride one lost with 940 hits. Each such hit checks seven retained
values and installs one. At stride eight the selector never switched,
yet detection and dispatch cost 15375 more than full. Alternation sent
all 512 cache attempts through cold initialization.

| Six traces in one boot | Full | Cached | Causal |
| --- | ---: | ---: | ---: |
| Execution | 654826 | 1264832 | 1045739 |
| Separate checked replay | 1398913 | 2734619 | 2152204 |
| Both traversals | 2053739 | 3999451 | 3197943 |

## Design and measurement boundary

[Max8](max8.h) stores eight i32 values by absolute index modulo eight.
Reject a scalar-only cache because a retained nonwinner can change
to INT32_MAX. Check the range before access. If the winner survives
and the intersection matches exactly, scan just the incoming interval.
Every miss replaces all eight slots. Version 1 starts full and uses
cached mode iff the last two accepted starts advanced by one. Bypass
discards the old snapshot. No future starts, tuning or training.

All profiles start at zero. Apply 1024 increments of 1 or 8, with
mixed runs starting at 1 and alternating every 1, 8, 64 or 512 increments.
For j = i mod 256, x[i] = ((j² + 17j + 3) mod 53) − 26.
The 263-value backing array includes seven repeated boundary values.
Absolute indices reach 8199. Only development inputs were used.
Freeze this rule and generator before any separate holdout evaluation.

Clang 21.1.8 `-Os`, LLD 23.1.1, QEMU 10.2.1 virt, one RV64IM Zicsr
TCG hart, icount shift 0, 32 MiB, no BIOS or NIC. The test entry
runs a signed probe before Max8 and the unchanged small kernel after.
Two cold boots matched including counters and PASS. The image used
9076 bytes, 1120 BSS, 12 padding and 4096 stack reserved, totaling
14304 of 16384. Max8 stack depth was not sampled.

One rdinstret interval per execution includes reset, generating starts,
slice selection, bounds, decisions, cache checks, updates, fallback,
switches and an ordered result and path digest store. The checked
traversal independently scans right to left for every result, inspects
each valid snapshot and counts events. Its separate interval includes
that execution. The measured traversal must match the checked digest.
The [Python oracle](max8_test.py) reconstructs maxima and choices and
checks the 32-bit digest and counts. A digest alone can collide.
Excluded stream setup, edge tests, boot, serial output, compilation,
host checks and Lean emission. An initial guest link needed memcpy
for copying test state. Replaying both prefixes independently fixed
that failure without a library. Build attempts were not timed.

## Checks and handoff

`python3 -B runtime/max8_test.py` passed. GCC 15.2.0 at `-O2` with
`-fsanitize=undefined,bounds -fno-sanitize-recover=all` also passed.
Parsed all 42 records and recomputed every fixed margin. The C tests
covered 17 displacements with 64 single-position overlap edits and
17 unchanged controls, backward ties, signed extremes, eight divergent
prefix pairs and 11 invalid ranges per strategy preserving output
and history. `python3 -B runtime/smoke.py` passed the combined replay,
linked refusals, Lean monitor and schedule checks, prior serial and
rollback tests and all 14 prior stack observations.

Max8 is an isolated test candidate. No new Lean theorem or deployment
eligibility. The existing mask proofs do not cover Max8, C, launcher,
costs or QEMU. No physical hardware, held-out programs or targets,
external benchmark scores or full repository gate in this lane.
Independent supervisor verification remains required.

**Next for research.** Extend the reported signed reduction result to
two eight-sample slices with arbitrary valid starts. Prove that retaining
a surviving rightmost maximum across an equal intersection and folding
the incoming interval recovers both the fresh value and its rightmost
absolute index, including backward ties. Cover full replacement on miss
and unmodified state on refusal.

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
