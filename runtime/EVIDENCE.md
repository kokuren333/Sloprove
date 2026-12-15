# Verify RV64 rolling cache resets and replay live extension recovery

2026-12-15. Reviewed the preliminary comparison, previous measurements,
local recompilation research and RV64 contract. Independently checked
both primary sources before editing.

- [Linux 6.12 livepatch §3.1](https://docs.kernel.org/6.12/livepatch/livepatch.html)
  describes placing `klp_update_patch_state()` in a kernel thread loop
  with locks released and state consistent. Use a completed dispatch.
  The ordinary four-window grant on B spans publications 11 through 14,
  so publication 12 requires an explicit yield. No stack inspection,
  concurrent patching or executable replacement here.
- [PostgreSQL nodeWindowAgg.c lines 817–890](https://doxygen.postgresql.org/nodeWindowAgg_8c_source.html#l00817)
  sets per-aggregate restart flags on nonoverlap or missing inverse
  support with a moving head. A failed `advance_windowaggregate_base`
  marks that aggregate for a restart. Apply the same independence to
  the two jobs. Here a setting change breaks continuity even when
  windows overlap. Linux informs when to change state and PostgreSQL
  informs which results to rebuild. Neither establishes guest costs.

## Running lifecycle

The [local replay](README.md#change-roll-8-while-both-jobs-are-running)
uses the changing starts of p. After the release at 12, end B's grant
for every l policy. Adaptive w and r require active ROLL 8 and use the
existing change routine. Disable at 12 clears both four-byte caches.
A publishes I and J in full. At 14 the injected stride-two trial fails
without changing active or undo. B publishes e and f in full. At 16
undo repeats the eligibility and activation checks and consumes the
saved setting. Rejected keeping the old seeds or collecting new ones
while off. Each job needs an accepted full count of its own on return.

[Schedule.lean](Schedule.lean) models a staged option and supplied trial
results. `change_cacheOK` and `publish_cacheOK` preserve the invariant
that each valid seed refers to an active option, a cursor in 1–16 and
the exact count at the last committed position in that immutable stream.
`publish_checked` covers an arbitrary proposed count, private veto or
mismatch, retry, one credit and unchanged peer. `disable_clears`,
`off_preserved` and `restore_after_failure` cover invalidation, work
while off, failed activation and single undo. `blockSum_exact` uses the
existing Sloprove `exec_emit` for fresh single and pair blocks on signed
bytes. `fresh_seed` relates both sums to cold publication, ignoring any
stale proposal. See [coverage](coverage.json). The C cache layout,
suspension decisions, dispatcher, CLI, probes and timing remain empirical.
No change to emitted blocks or admission. No sibling code imported.

## Offline checks

`python3 -B runtime/smoke.py` passed with Lean 4.36.0 warnings as errors,
clang 21.1.8 and QEMU virt 10.2.1 TCG icount. Two small and 43 console
boots per suite, one hart, 32 MiB RAM, no BIOS or NIC. A second run
produced byte-identical output. All 24 theorem names in the coverage
record matched local declarations. The new piped README
example passed. `SLOPROVE_POLICY='COUNT_LT 6'` exited 1 before boot.
Linked little-endian blocks with returns, live scratch, low fuel,
malformed input and wrong threshold controls passed.

- All 21 measured l replays matched independent per-job Lean sums
  and the Python release schedule at all 32 publications. The three
  boundaries had cursor pairs (8,4), (10,4), (10,6). Each replay
  had 14 dispatches, 11 switches, peak wait two, nine waits at
  that limit and 12 monitor events. Clean repeats matched exactly.
- In l6 the flipped P count recovered to 3 with one reference retry
  and one publication. A seeded at K then rolled at L. B seeded at g
  then rolled at h. Masks were `slides=254,65024 doubles=63488,398`.
  Fixed l4 gave the same records with `slides=510,65024 doubles=65024,510`.
  The failed trial preserved undo and a second undo after restore
  was refused. The H error also recovered with monitoring off.
- Missing, staged-only and disabled adaptive requests and an unknown
  mode were refused. Fixed l left active undo intact. Monitor and FAIR 2
  survived. All prior rolling, scheduler and monitor tests still passed.

## Instruction and memory costs

Retired instructions per policy from separate cold boots. The series
is clean, final-credit mismatch, clean. Setup includes monitor staging
and enable (331 + 114) plus rolling staging and enable (245 + 347) only
for adaptive policies. The last column repeats the fixed series on p
with no forced yield. It preserves per-job work but changes global order.

| Plan | Setup | Clean l | P error l | Total l | Uninterrupted p total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full f | 445 | 7627 | 7692 | 23391 | 23100 |
| A a | 445 | 7562 | 7627 | 23196 | 22905 |
| B b | 445 | 7596 | 7661 | 23298 | 23007 |
| Both i | 445 | 7529 | 7594 | 23097 | 22806 |
| Both strides e | 445 | 7336 | 7401 | 22518 | 22227 |
| Adaptive w | 1037 | 8523 | 8588 | 26671 | — |
| Adaptive r | 1037 | 8237 | 8302 | 25813 | — |

**Fixed e won.** Adaptive r lost 3295 with the same yield and 3586
against uninterrupted e. Every adaptive replay spent 91 on disable,
314 on failed activation and 357 on restore, including local checks.
These 762 instructions are already in the command total. The gap to
matched e was 592 setup plus three times 901. The remaining 139 per
replay includes dispatch checks, instrumentation and changed cache work.
The P command added 65 including decoding and retry. Mapping l to p once
at replay entry reduced the first r series from 25865 to 25813.
Moving transitions out of line raised l6 from 8302 to 8359 and added
120 image bytes, so the final build leaves inlining to clang.

| Build | Image bytes | Aligned BSS | Alignment | Reserved with 4096 stack | Headroom |
| --- | ---: | ---: | ---: | ---: | ---: |
| Small | 2355 | 64 | 13 | 6528 | 9856 |
| Console | 11702 | 240 | 10 | 16048 | 336 |

Console image grew by 895 bytes and reservation by 912. Three counters
use 12 bytes. Peak stack is unknown. Command totals include parsing,
dispatch, checks, cache updates, recovery, monitoring, trace writes
and final assertions. Exclude boot, UART waits and reads, formatting,
quit, host build and oracle work. No hardware, elapsed-time, energy,
general speed or optimality claim. No model evaluation, full gate,
commit or deployment. Release stays on hold.

**Research handoff.** Prove that ending a grant at the publication-12
release and then preferring the ready peer yields the three cursor pairs
above under the wait guard, including a private retry. This would link
the abstract cache steps to actual release and dispatch boundaries.

## Earlier results retained

2026-12-15. [pandas 2.2.3 roll_sum](https://raw.githubusercontent.com/pandas-dev/pandas/v2.2.3/pandas/_libs/window/aggregations.pyx)
removes departures before additions. [Spark 3.5.5 sliding frames](https://raw.githubusercontent.com/apache/spark/v3.5.5/sql/core/src/main/scala/org/apache/spark/sql/execution/window/WindowFunctionFrame.scala)
recompute changed buffers. Kept both controls. `slideTwo_exact`,
`slideTwo_blocks`, `reseed_slideTwo` and `last_mismatch` cover stride two
and final retry. The seven-profile r series lost 149813 to 148972 for e,
now 150148 to 149286. The six-profile H series now costs 127211 versus
126583. Fixed e still wins every p prefix through 16. Full still wins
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
projections and the abstract wait guard. Adaptive scheduling now costs
23531 versus 21635 fixed four, previously 23373 versus 21465. Fixed
one and two cost 26643 and 22399. The original P veto still passes.

[Zephyr Settings](https://docs.zephyrproject.org/latest/services/storage/settings/index.html#handlers)
and [MCUboot swaps](https://docs.mcuboot.com/design.html#boot-swap-types)
informed volatile monitor undo. Monitor lifecycle now costs 541952
adaptive versus 532362 fixed compact, previously 541988 versus 532390.
Each run retained 32 commits and checksum 4320.
[QEMU virt](https://www.qemu.org/docs/master/system/riscv/virt.html)
and [RISC-V counters](https://docs.riscv.org/reference/isa/v20260120/unpriv/counters.html)
support the offline observations. Small reference, adaptive, veto and
fixed compact stayed at 66504, 59380, 64283 and 58314. Earlier host-only
SmolLM2-135M-Instruct Q4_K_M hints matched 1 of 8 decisions with four
unsafe suggestions and three misses. One Luna COUNT_LT 7 proposal passed
independent intent. No general synthesis conclusion.
