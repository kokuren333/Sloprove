# Verify stride two RV64 rolling counts and test adaptive crossover

2026-12-15. Reviewed the preliminary comparison, prior rolling results,
local research notes and RV64 contract. Independently checked both
implementations before editing.

- [pandas 2.2.3 roll_sum](https://raw.githubusercontent.com/pandas-dev/pandas/v2.2.3/pandas/_libs/window/aggregations.pyx)
  lines 130–159 rebuild on the first window, nonmonotone bounds or no
  overlap. Otherwise the two loops remove every departure and add every
  arrival. Use this order for six shared samples. The compensated float
  operations and NaN handling give no integer bounds.
- [Spark 3.5.5 SlidingWindowFunctionFrame.write](https://raw.githubusercontent.com/apache/spark/v3.5.5/sql/core/src/main/scala/org/apache/spark/sql/execution/window/WindowFunctionFrame.scala)
  lines 426–455 maintain membership incrementally but on a changed buffer
  call `processor.initialize` and update from every buffered row. Keep a
  full eight-call control even at high overlap. Neither source measures
  this guest's call or cache costs.

## Decision and proof boundary

[ROLL 8](README.md#compare-rolling-counts) now offers fixed `e` and
adaptive `r` with two or four fresh compact calls. Keep the original
stride-one controls, including adaptive `w`. Rejected retuning suspension
before comparing the stronger fixed plan. Two consecutive unsupported
steps still suspend a job until a fresh seed in its next group of eight.
Each FIFO retains four private bytes for one replay. Only a checked
publication updates the seed. Attempt masks distinguish both strides.

[Schedule.lean](Schedule.lean) proves `slideTwo_exact` for an exact prior
count and six shared values. Removing the two bits leaves 0–7 then 0–6,
adding the two new bits gives 0–7 then the exact 0–8 count.
`slideTwo_blocks` uses Sloprove `exec_emit` for four fresh RV64 single
blocks on signed bytes. `reseed_slideTwo` covers a full mask sum from
arbitrary old state then a slide with two credits available.
`last_mismatch` covers a parity-based low-bit error and a sum retry at
credit one. These are abstract results. The [coverage record](coverage.json)
excludes C refinement, cache validity, control flow, UART and performance.
No new machine rewrite or change to [admission](Emit.lean).

## Offline checks

`python3 -B runtime/smoke.py` passed with Lean 4.36.0 warnings as errors,
clang 21.1.8 and QEMU virt 10.2.1 TCG icount. Two small and 30 console
boots, one hart, 32 MiB, no BIOS or NIC. Repeat output matched. Linked
little-endian pair and single with returns, live scratch, malformed bytes,
wrong threshold and low fuel checks passed. `SLOPROVE_POLICY="COUNT_LT 6"`
exited 1 before boot. All three piped README examples and the previous
rolling example passed after flushing the memory summary before QEMU.

- Seven policies ran 126 H-series, 112 repeated-phase and 147 P-series
  replays. Each matched the Python release schedule and Lean direct sums
  at all 32 ordered publications, including the peer. Each had 13
  dispatches, 11 switches, peak wait two, nine waits at that limit and
  12 monitor events. Exactly one reference retry per injected mismatch
  and none otherwise. All clean repeats matched.
- On `gR`, H published 4 once and I rolled to 5. On `g6`, P published
  6 once at the final A credit. Both had `doubles=65534,65534`.
  On `jr`, A suspended after two jumps, reseeded at ordinal 8 and reused
  at 9–15. Masks were `slides=0,3840 doubles=65024,254`.
- Missing stage, wrong version or width, NUL, overlong tails and unknown
  modes were refused. Disable, failed stride-two trial and restore cost
  96, 317 and 356 instructions. Disabled `g6` had zero attempts on both
  jobs and the same checked publications. Restore recovered both masks.
  Reverse undo, exhausted undo and independent scheduler settings passed.

## Measured tradeoff

Retired guest instructions. Each series starts cold per policy. Setup
charges 331 + 114 for the monitor and another 245 + 347 for adaptive
staging and activation. Profile rows are one clean replay excluding
setup. Both H and P fault commands cost 66 extra over clean, including
command decoding and recovery. Each series total includes setup once.

| Work | Full f | A a | B b | Both i | Both strides e | Adaptive w | Adaptive r |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Setup | 445 | 445 | 445 | 445 | 445 | 1037 | 1037 |
| Dense d | 6991 | 6704 | 6704 | 6415 | 6417 | 6420 | 6419 |
| Stride two g | 7247 | 7470 | 7470 | 7691 | 7333 | 7500 | 7335 |
| Mixed m | 7279 | 6992 | 7502 | 7213 | 7035 | 7120 | 7037 |
| Changing p | 7471 | 7422 | 7456 | 7405 | 7227 | 7312 | 7229 |
| Isolated t | 7375 | 7156 | 7156 | 6935 | 6889 | 6972 | 6891 |
| Paired u | 7407 | 7188 | 7188 | 6967 | 6921 | 7202 | 6923 |
| Jumps j | 7503 | 7590 | 7590 | 7675 | 7533 | 7696 | 7604 |
| Six profiles, clean H clean | 132151 | 129637 | 131269 | 128719 | 126307 | 129011 | 126935 |
| Seven profiles, clean P clean | 154726 | 152473 | 154105 | 151810 | 148972 | 152165 | 149813 |
| Sixteen p, H on eighth | 120047 | 119263 | 119807 | 118991 | 116143 | 118095 | 116767 |

**The previous crossover disappeared.** Fixed e won every p prefix.
At 13 runs w trailed by 1697 and r by 618. At 16 the gaps were 1952
and 624. On the six-profile mix r lost by 628, including 592 extra
setup and two per command. No suspension occurs there for r. Adding
j and moving the fault to P left r behind by 841. Full won g by 86
over e despite 256 versus 136 compact count calls. Fixed A won m.

Implementation mattered. The first g prototype with an out-of-line
four-call helper cost 8863 versus 8359 full. Inlining and using a
native-width trace offset gave 7927 versus 8025. Unrolling both the
eight-call count and direct check strengthened full. Keeping one attempt
mask pointer across the check reduced the resulting six-profile e total
from 131743 to 126307. All final policies use the same image and checks.

| Build | Image bytes (change) | Reserved bytes (change) | Aligned BSS | Alignment |
| --- | ---: | ---: | ---: | ---: |
| Small | 2355 (0) | 6528 (0) | 64 | 13 |
| Console | 10807 (+1429) | 15136 (+1424) | 224 | 9 |

Reservation includes a 4096-byte stack. Console headroom under the 16384
cap is 1248 bytes. Actual peak stack use is unknown. The interval includes
command handling, setup as listed, queue dispatch, selection, checks,
retry, monitoring, trace writes and final assertions. Excludes boot,
input waits and reads, formatting, quit, separate lifecycle probes, host
build and oracle work. No elapsed-time, energy, hardware, general speed
or global optimality claim. No model run, deployment or full gate here.
Release remains on hold.

**Research handoff.** Prove a bounded per-job cache invariant across
arbitrary interleavings of strides 1, 2 and 3, including clearing the
seed on suspension and retaining only the accepted count on retry.
Relate the local dispatch wait to the global two-job guard. This lane
used the existing RV64 proof tree without importing sibling changes.

## Earlier results retained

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
23373 versus 21465 fixed four, previously 26492 versus 24565. Fixed
one and two cost 26587 and 22247. The original P veto still passes.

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
