# Learn per job RV64 rolling policies and measure crossover after reset

2026-12-15. Reviewed the preliminary comparison, local recompilation
research, RV64 contract, runtime results and supplied sibling evidence.
Independently checked two primary sources before editing.

- [PostgreSQL 18 PREPARE](https://www.postgresql.org/docs/18/sql-prepare.html)
  in automatic mode averages estimated custom costs over the first
  five executions before comparing a generic plan. Plan selection
  considers replanning expense. Keep a preference across calls but
  reconsider it on each new invocation. Five trials would outlast
  a four-invocation phase here. No query cost estimator runs on guest.
- [SQLite optimizer §14](https://www.sqlite.org/optoverview.html#automatic_query_time_indexes)
  considers a statement-local automatic index when expected lookups
  exceed log N, given O(N log N) construction and O(N) scans. SQLite
  limits data reuse to a statement while PostgreSQL retains planning
  information across executions. Keep guest sample caches local and
  charge setup against every prefix. Neither database supplies an
  RV64 decision threshold.

## Decision and proof boundary

The [local console](README.md#learn-a-rolling-policy-across-invocations)
adds `y` under active ROLL 8. Keep one volatile byte per job. After
32 accepted publications and final checks, evaluate the immutable
profile at the last completed ordinal. Its start minus 15 equals the
sum of stride minus one over that job. This charges a double one and
an unsupported jump two. Observe even during full recomputation.
At the next invocation choose two-stride count reuse for scores 0–11
and full sums for 12–15. Begin with zero scores and invalid caches.
Reject carrying counts or predicate bytes across invocations because
a newly selected stream can have different windows at the same ordinal.
Only successful activation changes clear both scores. Refusals,
restaging and failed trials leave them intact. The existing live
lifecycle script can reset them, while learning itself requires an
uninterrupted activation during each replay.

The pre-edit smoke run measured clean dense `e` at 6391 versus
6935 full, and doubles at 7369 versus 7223. Linear interpolation of
these two gaps gives 15 × 544 / (544 + 146) ≈ 11.8 extra steps.
Use 11 as a heuristic cutoff. The fixtures do not resolve the exact
boundary. `j` and `g` both score 15 despite different overlap. Plans
react one call late and consult no future profile.

In [Schedule.lean](Schedule.lean), `stride_excess` proves the sum
identity and 0–15 bound for 15 positive steps from zero spanning at
most 30. `scores_reset` checks disable, failed activation and undo.
`learned_checked` proves one intended publication and one credit spent
for any score and optional proposed count. With an exact fast count
when present, `learned_retry` proves the retry flag equals the fault.
`learned_last` connects the recovered last credit to the bounded
observation. The existing Sloprove block and slide proofs supply
the arithmetic under their stated inputs. C profile generation,
implementation refinement, CLI, guest, QEMU and costs remain empirical.
No new transform or sibling code imported. See [coverage](coverage.json).

## Offline results

Two final runs of `python3 -B runtime/smoke.py` passed with identical
stdout hashes. Each booted two small and 72 console instances on QEMU
virt 10.2.1 TCG icount, one hart, 32 MiB RAM, no BIOS or NIC. Lean
4.36.0 with warnings as errors and clang 21.1.8. All 37 listed theorem
names matched declarations. Linked little-endian blocks with returns,
live scratch, low fuel, malformed and wrong threshold controls passed.
Separately, `SLOPROVE_POLICY='COUNT_LT 6' python3 -B runtime/smoke.py`
exited 1 with policy refusal and empty stdout before boot.

All 1730 rolling replies with traces per suite matched Lean full sums
and the independent Python release oracle. Python sums individual
stride penalties to check the guest shortcut. The new piped example
also passed separately. After `my` scored 0,15, `pY` used only A,
retried H and scored 7,8. Both jobs rolled on `gz`, recovered P once
and scored 15,15. Both recomputed on `dy`. Following `gyXZUgy`, both
seeded cold and attempted doubles at ordinals 1–15. The suite also
checked `l6` reset, refusal while off, undo exhaustion, extra staging,
fixed controls between learning calls and retry while bypassed.

## Retired instructions

Each column uses separate cold boots per policy, identical monitored
work in d → j → g → d order, quantum four, and a P fault on the
last g. Every invocation published 32 records, observed 12 low-credit
events and peaked at two intervening commits. Only the faulted replay
retried, exactly once. Fixed plans pay 438 for monitor setup. Learning
pays 1060 including rolling staging and activation, plus 93 + 327 + 389
for disable, failed trial and undo immediately before the first g.
Each prefix includes all prior commands for that policy.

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

**Short phases lost 2059.** No winning prefix. **Long doubles saved
2837** against the best complete fixed plan, about 0.36%. At each
prefix the harness minimizes the cumulative totals of eight fixed
policies. The leader changed from i to e to f and back to e in the
long series. Learning trailed by 60 after 53 invocations, led by 35
at 54 and stayed ahead through 112. This includes the return to dense
work. Sustained means only through the measured suffix.

On clean doubles, cold y cost 7431 then 7287 warm versus 7382 for e
and 7236 for f. Warm learning spent 51 above full but saved 95 against
e. Its P retry command cost 7330. Returning to dense cost 6991 then
6445 versus 6404 for e. Inlining the position calculation kept
the final observation inexpensive. The new fixed e dense path itself
rose 13 over the pre-edit run. Using the earlier e per-command costs
to estimate the long total gives 797224, still 1390 above y. This
cross-build estimate is separate from the matched boot measurements.

| Build | Image bytes | Aligned BSS | Alignment | Reserved with 4096 stack | Headroom |
| --- | ---: | ---: | ---: | ---: | ---: |
| Small | 2355 | 64 | 13 | 6528 | 9856 |
| Console | 11058 | 256 | 14 | 15424 | 960 |

Console image grew 548 bytes and reservation grew 576. Each local
cache remains five bytes. Clang `-fstack-usage` reported static
frames of 160 for kernel, 432 for run_queues and 224 for change.
Peak stack and physical fit remain unknown. Totals include parsing,
dispatch, independent checks, trace writes, retries, learning and
final assertions. Exclude boot, UART input waits, reply formatting,
quit, host build and oracles. No timing, energy or general performance
claim. No model run, full gate, commit, publication or deployment.
Keep the option experimental.

**Research handoff.** Extend the published FAIR 2 bypass model with
a fresh invocation boundary. Prove that projecting a complete
interleaving with a private P retry yields each job's last accepted
start and 15 positive differences exactly once. This would connect
the release schedule to the assumptions of `learned_last`. No
assumption that the sibling revision is in this tree.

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
