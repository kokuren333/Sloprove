# Check the committed RV64 prefix when a rolling count and its retry both fail

2026-12-15. Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md), runtime sources and supplied
lane evidence. Independently checked both primary sources before editing.

- [SQLite testing §§3.3–3.4](https://www.sqlite.org/testing.html) checks
  the post-crash database for completion or rollback and introduces I/O
  or allocation errors during recovery. Apply the second failure to the
  single reference retry. Here each window commits independently, so
  compare every earlier publication and require the failed window absent.
- [Linux 5.15 fault injection, proc entries](https://docs.kernel.org/5.15/fault-injection/fault-injection.html)
  targets an eligible call with `fail-nth`. A zero read indicates injection,
  a positive read means pending. SQLite motivates testing the resulting
  state. Linux motivates observing that each intended fault fired. Record
  both private sums before and after distinct bit flips. Neither source
  establishes volatile guest correctness. No host injection facilities used.

## Offline refusal and cold recovery

Run `python3 -B runtime/smoke.py` from the repository root. The
[ordinary console sample](README.md#check-refusal-when-the-retry-also-fails)
also passed separately. It stages the exact monitor and rolling lines
(15 and 11 ASCII bytes before LF), enables both, runs `g4` and quits.
The operator owns those keys. Only the trusted test build can add the
second error. Rejected a UART switch because it would give the operator
new authority and consume ordinary image space. The diagnostic replaces
the help menu with reporting code. All builds retain the existing final
count check and linked Lean blocks.

[The suite](smoke.py) booted the ordinary ELF, a separate test ELF and
the same ordinary ELF again. On fixed two-stride reuse, A's P is the
28th scheduled publication. Its count changed from 6 to 7. In the test
image the eight original calls returned 6 and the second flip made 4.
The independent count remained 6. Exactly one retry was recorded.
The guest halted with FAIL and QEMU status 1 before processing quit.

- The release-time oracle and Lean full sums predicted all 27 preceding
  triples through O. All 81 bytes matched and the remaining 16 bytes,
  including the terminator, were zero. Seven monitor events survived.
- Cursors 15 and 12 left credits 1 and 4. Both caches held six at starts
  28 and 22, with zero resume, gap and bits. The previous and proposed
  counts can coincide, so check positions too. Slide masks were zero
  and double masks 32766 and 4094 excluded P and all later work.
- Each ordinary boot recovered six at P once and completed 32 records,
  12 events and the same instruction totals. A separate host check
  rejected nine edited copies of the actual failure output covering
  either missing flip, an extra event, cursor, cache or mask change,
  changed earlier triple, appended P and a reply after failure.

## Measurements and limits

The runtime suite passed in one 38.3 s host sample with Python 3.14.4
and QEMU 10.2.1 virt, one TCG hart, icount, 32 MiB RAM, no BIOS or NIC.
It exercised two small boots, 75 ordinary console boots with 1732
completed rolling replies, both diagnostic images and four additional
channel boots. Each scripted QEMU run has a 12 second limit. Live
scratch, fuel, malformed block, wrong cutoff, link and undo controls
passed. Clang preprocessing matched the starting revision byte for byte
for small, ordinary console and scratch builds.

| Image | Pair | Single | Bytes | BSS | Reserved | Free of 16384 | Probe instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Small | 0x80000b08 | 0x80000b14 | 3072 | 64 | 7232 | 9152 | 382 |
| Console | 0x800025c0 | 0x800025cc | 11632 | 256 | 15984 | 400 | 380 |
| Scratch fault | 0x800025f4 | 0x80002600 | 11680 | 256 | 16032 | 352 | 381 |
| Retry fault | 0x8000293c | 0x80002948 | 11831 | 272 | 16208 | 176 | 380 |

Reservation includes alignment and a 4096-byte stack. Peak use is
unknown. Stage and enable cost 1444. Ordinary `g4` cost 7439 including
dispatch, checking, reuse, recovery and publication, totaling 8883
or 9263 with the probe. The diagnostic counted 6573 through detection
including instrumentation, totaling 8017 or 8397 with the probe.
It excludes the dump and terminal halt. Both intervals omit other
boot work, UART waits, formatting and quit. Less completed work gives
no performance advantage. In the ordinary fixed controls with the same
P error, full recomputation cost 7293, beating two-stride reuse by 146.
Neither fixed policy needs rolling activation. With monitor setup alone
they cost 8114 and 8260. The longer monitor comparison still lost 9591
adaptive versus fixed compact.

[Coverage](coverage.json) separates this fixture from the proofs.
`Schedule.rejected` applies separately to each abstract mismatch.
`retry_once` assumes an exact mask sum on retry. The injected change
happens after that computation. C dispatch, credit, cache and publication
order, diagnostic fidelity, ABI and dead scratch, linked calls and returns,
unchanged files through loading and QEMU remain assumptions or empirical
checks. This is a snapshot before termination and a fresh restart.
No persistent rollback, new proof, model or token trial, physical speed
claim, full repository gate or deployment.

**Next for the self-improvement lane.** On the generated-plan double
failure, compare the last accepted slot and remaining credit as well
as the publication prefix. Check that a fresh offline invocation begins
at slot zero and matches its clean control. Keep plan transport on the
development side. No sibling revision is assumed present.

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
