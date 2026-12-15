# Measure shared RV64 stack use during extension rollback and retry refusal

2026-12-16. Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md), supplied lane evidence and
the runtime sources. Independently checked these references before editing.

- [QEMU system invocation](https://www.qemu.org/docs/master/system/invocation.html)
  specifies one guest instruction per TCG block with `one-insn-per-tb=on`
  and address ranges for `-dfilter`. Local 10.2.1 `-d help` describes
  `cpu` as pre-entry registers and `nochain` as disabling block chaining.
  A pre-entry value alone cannot show an adjustment took effect, so
  also sample the next instruction. A full linked-range trace on
  `my pz` exceeded 12 s even with debug output discarded.
- [RISC-V psABI v1.0 §2.1](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-procedure-calling-convention.html)
  requires downward growth and 128-bit alignment throughout standard
  procedure execution. QEMU supplies observations. The ABI supplies a
  separate criterion for each pointer, including intermediate values.
  The ABI gives no stack size guarantee. Use the linked `bss_end` and
  `stack_top` for the 4096-byte interval.
- [RISC-V base instruction formats and integer operations](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
  place rd in a fixed field and sign-extend ADDI's 12-bit immediate.
  Filter on writes to x2 in this fixed-width build. Exclude stores and
  branches, require ADDI from x2 after initialization and compare the
  signed delta with the next observed pointer. Reject other write forms.

## Shared stack across cold replays

Kept the existing timeout and used [filtered register observation](stack_test.py).
Rejected adding stack painting or a UART reporting command. Either would
change the measured guest and the retry image has only 64 bytes of linked
headroom. No changes to guest code, operator authority or proposal format.
The observer streams up to 4 MiB of debug data per boot. It checks the
initialized pointer at entry + 8, each observed adjustment and successor,
and a final store before a self jump. It counts consecutive identical PC
and sp pairs once. No repeats occurred in the recorded run.

`python3 -B runtime/smoke.py` passed with both sizes, the two diagnostic
builds, Lean emission and schedule oracle, serial controls, link and channel
refusals. All ten extra cold boots matched the checked untraced UART bytes
and exit status, including both expected exits of 1. Nine synthetic
traces failed as intended, including misalignment, both bounds, missing
observations and a wrong delta. The duplicate control passed.
`python3 -B runtime/smoke.py --replay` and the [my pz console sample](README.md#check-refusal-when-the-retry-also-fails)
also passed separately. Use only the operator's two exact v1 lines
(15 and 11 ASCII bytes before LF), enable keys and `mypzq` for that sample.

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

Reservation includes alignment, BSS and the entire shared stack.
One TCG hart, icount, 32 MiB QEMU RAM, no BIOS or NIC. The
[observations](coverage.json) assume unchanged ELF and linked code,
aligned execution, complete selected QEMU frames and the C callers'
ABI and scratch discipline. A wholly missing balanced call can escape
this test. No proof of C stack accesses, worst-case depth, linked
execution, OS security, timing or MCU suitability. No model trial,
deployment or full repository gate in this lane.

**Next for self-improvement.** Compare the same mixed then phased
inputs and P error with fixed e. Report the caller's stack reservation,
observed depth and untraced setup plus retry cost separately. Keep the
in-dispatch activation case distinct from ordinary rolling work.
No sibling revision is assumed present.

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
