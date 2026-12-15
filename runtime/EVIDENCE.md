# Probe signed RV64 calls and scratch before monitor activation

2026-12-15. Reviewed the preliminary comparison, local recompilation
research, RV64 and caller contracts, runtime sources and supplied sibling
evidence. Independently checked the following primary specifications.

- [RISC-V psABI 1.0 §2.1.1](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-procedure-calling-convention.html)
  widens signed int arguments to XLEN and returns a two-word aggregate
  in a0 and a1. [Table 1](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-register-convention.html)
  leaves both caller-saved. Use an explicit two-long return in the
  diagnostic to observe both registers. A normal scalar return offers
  no such guarantee for a1.
- [RV64I 2.1 §§3.2.1 and 3.3](https://docs.riscv.org/reference/isa/v20240411/unpriv/rv64.html)
  specifies that ADDIW with zero immediate sign extends the low word.
  LW sign extends and LWU zero extends. The ABI specifies the required
  input, the ISA supplies an independent test. Compare a0 to SEXT.W
  before dispatch and refuse a mismatch without repairing it. Neither
  specification establishes the behavior of a particular linked caller.

## Probe and refusal

[Offline replay](README.md#replay-the-checked-monitor-offline) runs with
`python3 -B runtime/smoke.py --replay`. Development data remains a
maximum of 32 ASCII bytes with only `COUNT_LT 7` accepted. Eight fixed
operator commands and quit use a 12 second QEMU timeout. No guest model,
code upload, new command or update authority.

[probe_registers](Emit.lean) specializes `exec_emit` and `low_credit`
for every signed i32 input at fresh abstract entry. With fuel two and
one respectively, the pair and single leave zero spare and give the
bit for x ≤ 6. The pair changes a1 from 101 to 7. The single preserves
−103. The [diagnostic](probe.S) deliberately observes live scratch.
Only production calls with dead scratch can use the shortening.
Reject checksum-only acceptance because even reversing these calls
would give identical predicate bits.

Both cold images and each trial to turn monitoring on check both
forms on −2147483648, −1, 0, 6, 7, 8 and 2147483647. Each returned
four alerts. The guest checks full register values per input before
accepting totals. In a separate local inspection the flat tables
matched all seven values. Reconstructing each wrapper's AUIPC and
[JALR](https://docs.riscv.org/reference/isa/v20240411/unpriv/rv32.html)
target from executable ELF words, including signed low offset and
clearing bit zero, gave the addresses below. This was a one-time
inspection. The smoke suite exercises the calls and checks the named
blocks and returns in both mappings on each build.

The extra test console expects 4294967193 instead of −103 only for
`+` with an undo point. The low 32 bits agree. Both Lean blocks remain
unchanged. The trial failed after 157 instructions with active, staged
and undo still (0,1,1). Fixed work counted zero events. Restore cost
506 and reached (1,1,0). Another restore failed and fixed work counted
12 events. Both runs committed 32 batches with checksum 4320. The
ordinary `!` boundary fault remains independent.

## Measurements

`python3 -B runtime/smoke.py` passed on QEMU virt 10.2.1, one hart,
32 MiB, TCG icount, no BIOS or NIC. Two small, 73 standard console and
one fault console boots passed. All 1730 rolling replies matched.
Lean and C warnings were errors. The live-scratch, low-fuel, malformed,
wrong-threshold, swapped-label, damaged-return and rollback controls
passed. A separate [coverage](coverage.json) check found all 39 local
theorem declarations. Default replay, explicit `COUNT_LT 7` with stray
stdin and the manual console example agreed on guest replies. Six
host bodies exited 1 before boot with empty stdout, covering threshold
6, a newline with keys, leading zero, 33 bytes, a version prefix and a
non-ASCII digit.

| Image | Pair | Single | Bytes | BSS | Reserved | Free of 16384 | Cold probe instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Small | 0x80000b08 | 0x80000b14 | 3072 | 64 | 7232 | 9152 | 382 |
| Console | 0x800025c0 | 0x800025cc | 11632 | 256 | 15984 | 400 | 380 |
| Fault console | 0x800025f4 | 0x80002600 | 11680 | 256 | 16032 | 352 | 381 |

Against the pre-edit run the regular images grew by 717 and 574 bytes.
Reservations rose by 704 and 560 after alignment. BSS stayed constant.
Clang 21 reported an 80-byte static probe frame in both builds. One
16-byte assembly frame is nested at a time. The 4096-byte stack
reservation is unchanged. Peak use and physical MCU fit remain unknown.

The cold counter covers the probe and its check outside the workloads.
Serial costs include dispatch, parsing, rechecks, recovery and reuse.
The eight commands rose from 60038 to 61187, including 2243 for
controls and 58944 fixed work. With the cold probe this totals 61567.
The longer lifecycle charged both plans 2184 for controls and included
one veto. Adaptive lost 543057 to 533466 fixed compact, a gap of 9591.
Small reference, adaptive, veto and fixed stayed at 66504, 59380, 64283
and 58314. These counters exclude other boot work, UART waits, formatting,
quit, development checks and builds. No elapsed-time or energy claim.

The proof stops at the block boundary. C, argument passing, production
scratch liveness, assembly calls and returns, linker, loader, unchanged
files, UART authority, QEMU, isolation and performance remain assumptions
or empirical checks. No model trial, token or monetary measurement,
full verification gate, commit or deployment here.

**Next for the independent evaluation lane.** Replay the seven signed
inputs with a1 initialized to 101 and −103 respectively. Compare each
full register pair to the abstract result and include the upper-word
mismatch as a control. Report the diagnostic cost apart from the
production dead-scratch comparison. No sibling code is assumed present.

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
