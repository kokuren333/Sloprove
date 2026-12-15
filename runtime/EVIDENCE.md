# Bind offline monitor replay to checked RV64 entry points

2026-12-15. Reviewed the preliminary comparison, local recompilation
research, RV64 and caller contracts, runtime sources and supplied
sibling evidence. Independently checked the following primary sources.

- [LLVM llvm-nm command guide](https://llvm.org/docs/CommandGuide/llvm-nm.html)
  specifies `--defined-only`, BSD output and `--radix=x` for hexadecimal
  symbol addresses. Require one global text definition each for
  `_start`, `original` and `compact`. A symbol table locates labels
  but cannot establish which bytes the loader places there.
- [QEMU 10.2.1 RISC-V boot](https://raw.githubusercontent.com/qemu/qemu/v10.2.1/hw/riscv/boot.c)
  lines 222–231 use the low load address for a kernel ELF and pass
  no translation function. Its [ELF loader](https://raw.githubusercontent.com/qemu/qemu/v10.2.1/include/hw/elf_ops.h.inc)
  lines 394–408 and 458–466 use `PT_LOAD`, `p_offset`, `p_filesz` and
  `p_paddr`. Check the executable file bytes in the ELF handed to QEMU
  as well as the flat offsets. Pin the low address, ELF entry and
  `_start` to 0x80000000 for this script. Reject split physical and
  virtual addresses and overlapping loads. These are local layout
  constraints. QEMU supports other layouts.

## One offline replay

[Run the example](README.md#replay-the-checked-monitor-offline) with
`python3 -B runtime/smoke.py --replay`. Keep the existing development
body, capped at 32 ASCII bytes, separate from operator-owned v1 UART
commands. The launcher removes the proposal variable from the child
environment. It passes the body to `lake env lean` as one argument. The guest
receives eight predetermined commands and quit, with a 12 second QEMU
timeout. Interactive UART remains a trusted local operator interface.
There is no guest installation, code upload or change to permissions.

[approved_monitor](Emit.lean) proves every successful `approveText`
selects the fixed mask, infers its six-node `Raw` expansion in a
one-integer context to exactly `spec.source` and yields the reference
pair and the fuel-two rewrite. The prior `low_credit` theorem pins
the intent to x ≤ 6. The restricted RV64 result assumes a fresh call
with sign-extended i32 in a0 and dead a1. The host separately checks
little-endian bytes plus `ret` at four-byte aligned entry addresses.

Reject relying on whole-image uniqueness alone. In both builds
`llvm-objcopy` exchanged the ELF symbol names while the flat bytes
remained identical. The old occurrence condition still held. The new
check refused the pair at the wrong address. With symbols and flat
image held fixed, a separate in-memory copy with the compact return
zeroed failed the ELF check. Neither negative fixture was booted.

## Observations

`python3 -B runtime/smoke.py` passed with warnings as errors in Lean
and C. Two small and 73 console boots passed on QEMU virt 10.2.1,
one hart, 32 MiB, TCG icount, no BIOS or NIC. All 1730 rolling
replies matched. All 38 theorem names in the coverage file matched
local declarations. Live scratch, low fuel, malformed bytes, wrong
threshold and private retry controls remained in place.

| Build | original | compact | Image bytes | Padding | BSS | Reserved with 4096 stack | Free of 16384 |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Small | 0x8000087c | 0x80000888 | 2355 | 13 | 64 | 6528 | 9856 |
| Console | 0x800023b4 | 0x800023c0 | 11058 | 14 | 256 | 15424 | 960 |

Standalone default replay and explicit `COUNT_LT 7` with a stray
`q` on stdin gave identical stdout. The manual `--console` example
matched the guest replies. Wrong staging and the failed probe each
preserved active, staged and undo at (0,1,1). Restore yielded (1,1,0)
once. A second restore was refused. Fixed compact published 32 batches,
checksum 4320, 12 low-credit events and no vetoes. Six host proposals
exited 1 with empty stdout before boot, covering threshold 6, a newline
with command keys, leading zero, 33 bytes, a version prefix and a
non-ASCII digit.

The eight commands retired 60038 instructions including 1094 for
controls and 58944 for fixed work. In the matched longer monitor
lifecycle, adaptive lost 541908 to 532317 fixed compact. Both included
1035 for controls and a veto. Small boot reference, adaptive, rollback
and fixed cost 66504, 59380, 64283 and 58314. Serial counts include
parsing, dispatch, checks, retries and final assertions. They exclude
boot, UART waits, formatting, quit, development checks and build costs.
Guest images and memory reservations stayed the same size. No
wall-time or energy conclusion.

[Coverage](coverage.json) distinguishes the proof from the Python
checks. The assumed local build, unchanged ELF until use, C dispatch,
ABI, scratch liveness, assembly return, loader, UART authority and
emulation remain outside Lean. Peak stack and MCU fit are unknown.
No general compact source parser or model task benchmark was supplied.
No model run, token or monetary cost, full gate, commit or deployment.

**Handoff to the development harness lane.** Supply one versioned
compact source fixture and its independently checked integer expression
for comparison with `monitorRaw 7`. Include a stale version and a
well-typed cutoff 6 as refusals before replay. Keep model text out of
UART and account for prompt and repair tokens separately. No sibling
implementation is assumed present here.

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

The d → j → g → d series below reproduced in this run. Charge 438
for fixed setup, 1060 for learning setup and 93 + 327 + 389 for
learning reset before g. Inject a P error on the last g for all.
Each run has 32 records, 12 events and a maximum gap of two.

| Policy | 4,4,4,4 | 16,16,64,16 |
| --- | ---: | ---: |
| Full f | 114959 | 805679 |
| Adjacent A a or B b | 114039 | 812703 |
| Adjacent both i | 113087 | 819503 |
| Both strides A o | 113207 | 802271 |
| Both strides B v | 113205 | 802269 |
| Both strides both e | 111455 | 798671 |
| Ordered bytes k | 121215 | 859023 |
| Learned y | 113514 | 795834 |

Short phases lost 2059 with no winning prefix. Long doubles saved
2837 against the best whole fixed policy. Learning trailed by 60 at
53 invocations and led by 35 at 54, staying ahead through 112.
Warm doubles cost 7287 versus 7382 for e and 7236 for full. Returning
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
This run measured 27640 and 26059 versus 22536. The packed signed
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
