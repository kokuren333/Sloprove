# Test separation of proposals and operator commands in offline RV64 replay

2026-12-15. Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
RV64 and caller contracts, runtime sources and supplied sibling reports.
Independently checked both primary sources before editing.

- [Python 3.14 subprocess](https://docs.python.org/3.14/library/subprocess.html)
  specifies that `input` uses a pipe, `env` replaces the inherited environment
  and the `subprocess.Popen` audit event exposes executable, arguments,
  directory and environment. Use real child launches and check the
  effective proposal environment at each one. The event omits stdin
  bytes, so vary stdin and compare actual guest effects.
- [QEMU 10.2.1 qemu-options.hx, character devices](https://raw.githubusercontent.com/qemu/qemu/v10.2.1/qemu-options.hx)
  lines 3694–3702 describe implicit sharing of stdio with the monitor
  under `-serial mon:stdio` and `-nographic`. Python controls delivery to
  the process. QEMU chooses the recipient. Check the actual argument
  vector including `-display none -monitor none -serial stdio` and
  `-nic none`. Neither source establishes operator identity or isolation.

## Offline replay and authority

Run `python3 -B runtime/smoke.py --replay` from the repository root.
The optional development body is at most 32 ASCII bytes. Only
`COUNT_LT 7` passes the fixed intent. It selects the existing six-node
AxiomLang expansion. The local build owns all linked code, checks and
budgets. The operator can select volatile settings through UART.
Keep proposal text out of the command stream because keys after a line
delimiter are independently actionable. Reject using a nonzero exit
alone as evidence of pre-boot refusal since a failed boot can also exit
nonzero.

[The suite](smoke.py) runs [an observer](replay_test.py) in a fresh
process for each case, after the ordinary builds. It uses the real
launcher and tools. Each invocation has a 180 second test timeout.
Scripted QEMU replay keeps its 12 second limit. The interactive console
normally waits for the operator.

- Wrong cutoff 6 and the accepted spelling followed by LF and `+fq`
  each reached only the Lake invocation of `Emit.lean` as one intact
  argument. Both returned 1 with policy refusal and empty stdout.
  Neither started a guest build or QEMU. No fallback masked a refusal.
- Default, explicit and explicit with operator keys on stdin matched
  byte for byte on replay stdout, including the test SHA-256 of the
  entire temporary ELF just before launch. No direct tool inherited
  the proposal variable. Each successful run checked both linked
  entries and the signed register probes.
- The same keys through `--console` inserted one fixed run after the
  refused stage and failed trial, while active, staged and undo stayed
  (0,1,1). It cost 58559 retired instructions with zero events. Restore
  cost 498, reaching (1,1,0). The second restore was refused at 59.
  Fixed work then counted 12 events. Both runs committed 32 batches
  with checksum 4320. All other guest replies matched exactly.

## Measurements and limits

`python3 -B runtime/smoke.py` passed on Python 3.14.4 and QEMU 10.2.1
virt with one TCG hart, icount, 32 MiB RAM, no BIOS or NIC. The original
two small, 73 console and one scratch fault boots passed, including
1730 rolling replies and the existing low fuel, live scratch, malformed
block, wrong cutoff, link and rollback controls. Four additional console
image boots passed. One focused run of the six new cases took 23.5 s
with prebuilt dependencies. The complete runtime suite took 37.5 s in
a separate run. These host samples include repeated Lean checks and
builds. Direct launcher runs without the observer also matched the
documented manual console replay. [Coverage](coverage.json) matched all
39 local theorem declarations.

| Image | Pair | Single | Bytes | BSS | Reserved | Free of 16384 | Cold probe instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Small | 0x80000b08 | 0x80000b14 | 3072 | 64 | 7232 | 9152 | 382 |
| Console | 0x800025c0 | 0x800025cc | 11632 | 256 | 15984 | 400 | 380 |
| Fault console | 0x800025f4 | 0x80002600 | 11680 | 256 | 16032 | 352 | 381 |

No guest source or resource change. The reservation includes the
4096-byte stack. Peak stack remains unknown. The eight replay commands
still cost 2243 for controls and 58944 for fixed work, totaling 61187
or 61567 with the cold probe. The extra console run brings those
figures to 119746 and 120126. Serial costs include dispatch, checking,
recovery and reuse, excluding other boot work, UART waits, formatting
and quit. The longer monitor lifecycle with one veto cost 543057
adaptive versus 533466 fixed compact, a loss of 9591 including 2184
for controls on each side. Small reference, adaptive, veto and fixed
remained 66504, 59380, 64283 and 58314. No speed or energy claim.

Lean covers the fixed expansion and restricted RV64 semantics. The
observer checks direct Python launches only. Build inputs, tool
descendants, unchanged files between inspection and loading, C command
parsing and state transitions, ABI, linked calls and returns, dead
production scratch, loader and emulator remain assumptions or empirical
checks. Matching digests do not authenticate an update. No guest update
path, new proof, model or token trial, full repository gate or deployment.

**Next for the product lane.** In its own compact predicate replay,
hold the operator script fixed while changing only the proposed cutoff.
Require a wrong but well-typed cutoff to stop before guest build and
compare the accepted default and explicit artifacts at launch. Keep
the host plan separate. No sibling revision is assumed present.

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
