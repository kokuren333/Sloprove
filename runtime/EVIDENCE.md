# Check learned RV64 rolling scores after a terminal retry failure

2026-12-16. Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md), runtime implementation and
supplied lane evidence. Independently checked these primary sources.

- [Zephyr Settings, loading data](https://docs.zephyrproject.org/latest/services/storage/settings/index.html)
  describes `settings_load()` calling `h_set` for individual settings
  and issuing `h_commit` after all data loads. Test the analogous
  completion condition here by training both jobs and inspecting both
  scores when the next replay stops early. Callback order alone gives
  no atomicity guarantee.
- [SQLite savepoints §2](https://www.sqlite.org/lang_savepoint.html)
  describes `ROLLBACK TO` rewinding to a mark within the transaction.
  An inner `RELEASE` can still be undone by an outer rollback. Zephyr
  separates loading from activation. SQLite distinguishes nested
  rollback scopes. Our guest keeps accepted windows visible when a
  replay fails, so check the prefix and the last completed scores
  separately. There is no enclosing database transaction or durability.

## One failed replay after training

The [ordinary console sample](README.md#check-refusal-when-the-retry-also-fails)
passed before editing. Stage the two exact v1 lines (15 and 11 ASCII
bytes before LF), enable each, run `my` then `pz` and quit. Only the
trusted `TEST_BAD_RETRY` build adds a second error. Rejected a new
UART fault key to keep operator authority and normal images unchanged.
No proposal controls the script, injection or policy limits.

- Both ordinary cold boots learned (0,15) on `my`. On `pz` A reused
  counts and B recomputed. P changed from 3 to 2, the eight original
  calls returned 3, and one retry sufficed. Each completed replay
  had 32 publications and 12 low-credit events. Scores ended at (7,8).
- In the diagnostic, the retry changed from 3 to 1 against expected 3.
  Exactly one retry, 27 publications through O, seven events and
  scores (0,15) preceded FAIL and QEMU exit 1 before quit. A retained
  count 2 at start 20, masks 510 and 32256, and one credit. B had
  four credits and no seed. The next ordinary boot matched the first.
- The release-time schedule and Lean full sums predicted all 81 prefix
  bytes. The shared log still held the last five triples from `my`
  plus a NUL. Checking for zero padding here would reject correct
  behavior. The host rejected edits to (7,15), (0,8), (7,8) and an
  early write of the correct P triple over the old one.

## Tests and limits

`lake env lean -DwarningAsError=true --run runtime/Schedule.lean` and
`python3 -B runtime/smoke.py` passed. The suite took 38.6 s in one
host run with Python 3.14.4 and QEMU 10.2.1. It ran two small boots,
87 ordinary console boots, two retry diagnostics, one scratch diagnostic
and four additional channel boots. Wrong threshold, live scratch,
malformed block, low fuel, link binding, undo and channel checks passed.
Each scripted guest uses one TCG hart, icount, 32 MiB RAM, no BIOS or
NIC and a 12 s timeout. No new dependencies.

| Image | Pair | Single | Bytes | BSS | Reserved | Free of 16384 | Probe instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Small | 0x80000b08 | 0x80000b14 | 3072 | 64 | 7232 | 9152 | 382 |
| Console | 0x800025c0 | 0x800025cc | 11632 | 256 | 15984 | 400 | 380 |
| Scratch fault | 0x800025f4 | 0x80002600 | 11680 | 256 | 16032 | 352 | 381 |
| Retry fault | 0x800029a0 | 0x800029ac | 11943 | 272 | 16320 | 64 | 380 |

Reservation includes alignment and 4096 stack bytes. Peak use is unknown.
The diagnostic omits help and costs 112 more reserved bytes than before.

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

[Schedule.final_retry_scores](Schedule.lean) proves the abstract result
for A at cursor 15 after a missed offer. A second mismatch preserves A
and both scores. A successful retry commits A. The completion rule
selects supplied pending scores only when B has also reached 16.
[Coverage](coverage.json) distinguishes this rule from observations.
C score writes, diagnostic fidelity, cache, release and publication
order, ABI and dead scratch, linked calls and returns, file stability
through loading and QEMU remain assumptions or empirical checks.
The snapshot precedes termination. No persistent recovery, in-place
resume, model or token trial, deployment or full repository gate here.

**Next for research.** Relate a two-job schedule prefix to the two
committed cursors through a rejected final retry, including the case
where A recovers while B still has work. Show that completed projections
supply the two stride sums used by the completion rule. No sibling
revision is assumed present.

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
