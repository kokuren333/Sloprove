# Verify reversible rolling alert counts and measure RV64 crossover

2026-12-15. Reviewed the preliminary comparison, earlier queue results
and local RV64 contract before editing. Independently checked both
primary sources.

- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  requires the inverse to recover the exact state. Returning null from
  `minvfunc` requests recomputation. Its floating-point example loses a
  small addend. Use bounded integer counts and reseed on any missed start.
- [SQLite window functions §5](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  removes the oldest contribution via `xInverse`, inserts via `xStep` and
  reads without destroying context via `xValue`. Its sum goes from 12 to
  16 after removing 4 and adding 8. This separates observation from
  mutation, while PostgreSQL also specifies a fallback. Compute privately
  and publish only after a direct sum agrees. Neither API establishes
  rollback, resource bounds or a performance gain for this guest.

## Decision and proof boundary

[ROLL 8](README.md#compare-rolling-counts) keeps one four-byte cache per
FIFO for one replay. A shared cache would confuse job switches with sample
adjacency. Use two compact calls only at consecutive starts. On a gap
recompute, and in adaptive mode suspend reuse after two consecutive gaps
until the next group of eight. The first prototype suspended after one.
It lost 1844 instructions to fixed rolling across d, g, m, p and t,
including 1774 on isolated gaps before activation costs. That motivated
the second observation and an additional paired-gap stress case u.

[Schedule.lean](Schedule.lean) proves the residual is 0–7 and the result
is 0–8 and exact given a correct prior count and seven shared samples.
`slide_blocks` uses `exec_emit` for both fresh RV64 singles on signed
bytes. `rejected` preserves cursor, position and count. `retry_once`
spends one available credit after rejection. The [original admission](Emit.lean)
still requires a fresh dead a1 and pair fuel two. No new instruction
rewrite. [Coverage](coverage.json) separates these model results from C,
cache validity, scheduling, toolchain, UART, lifecycle and measurements.

## Offline checks

`python3 -B runtime/smoke.py` passed with Lean 4.36.0, clang 21.1.8
and QEMU virt 10.2.1 TCG icount, one hart, no BIOS or NIC. Two small and
19 console boots passed. Both images contained the linked little-endian
pair and single with returns. Live scratch, low fuel, malformed bytes and
wrong threshold controls passed. `SLOPROVE_POLICY="COUNT_LT 6"` exited 1
before boot. All three piped [console examples](README.md) passed.

- Each of 90 comparison runs and 80 phase replays checked all 32 IDs,
  dispatch markers and counts against Python release times and Lean
  direct sums at the selected starts. Both streams cover starts 0–30.
  Fixed quantum four produced 13 dispatches, 11 switches, peak wait two,
  nine waits at the limit and twelve monitored events per run.
- The H fault flipped the tentative count before comparison. Dense H
  retried through the pair, published 1 once and rolled to I with 0.
  Both attempt masks were 65534. Peer results were unchanged. Gaps,
  resumption and the paired-gap lost opportunities matched the masks.
- Wrong width, version, missing stage, unknown mode, NUL and overlong
  tails were refused. Disable, failed probe and restore cost 89, 272
  and 309 respectively. Undo survived the failed probe. Reverse undo,
  exhausted undo and independent monitor and scheduler settings passed.

## Measured tradeoff

Retired guest instructions in the same console image. Each column
started from a cold boot. Monitor staging and activation cost 440.
Adaptive also paid 244 to stage and 302 to activate. Each profile row
sums normal, H fault and normal again, excluding the setup row. The
total includes setup once. All normal repeats matched.

| Profile | Full | Roll A | Roll B | Roll both | Adaptive |
| --- | ---: | ---: | ---: | ---: | ---: |
| Setup | 440 | 440 | 440 | 440 | 986 |
| Dense d | 24138 | 22539 | 22546 | 20937 | 20947 |
| Stride two g | 23946 | 24372 | 24379 | 24795 | 24523 |
| Mixed m | 24426 | 22827 | 24859 | 23250 | 23119 |
| Changing p | 24714 | 24060 | 24202 | 23538 | 23407 |
| Isolated gaps t | 24714 | 23385 | 23392 | 22053 | 22159 |
| Paired gaps u | 25098 | 23769 | 23776 | 22437 | 23497 |
| Total | 147476 | 141392 | 143594 | 137450 | 138638 |

**Fixed rolling won the mix by 1188 instructions.** Suspending after
paired gaps skipped useful overlap. Dense fixed rolling cost 6953 per
normal run versus 8020 full. Stride two reversed that ordering at 8239
versus 7956. All static controls use the shared dispatch implementation.

A separate cold boot per policy replayed p sixteen times with one H fault
on replay eight. A changes from stride one to two and B from two to one.
Adaptive cost 7776 normally and 7855 with recovery. Fixed rolling, best
among the four fixed plans at every prefix, cost 7820 and 7898.
Including setup, adaptive trailed by 19 after twelve runs, **first led
by 25 at thirteen** and finished at 125481 versus 125638, saving 157.
This small crossover is specific to repeated phase changes in this image.

The interval includes command handling, setup as listed, queue dispatch,
selection, both count checks and retries where applicable, monitoring,
trace recording and final assertions. Excluded are boot, UART input
waits and reads, reply formatting, quit, separate operator tests, host
build and oracle work. No elapsed-time, energy, hardware or general
speed claim. No model run, deployment or full verification gate here.

| Build | Image bytes (change) | Reserved bytes (change) | Aligned BSS |
| --- | ---: | ---: | ---: |
| Small | 2355 (0) | 6528 (0) | 64 |
| Console | 9378 (+1842) | 13712 (+1872) | 224 |

The console uses 14 alignment bytes plus a 4096-byte stack reservation
under the 16384-byte cap. Actual stack peak is unknown. QEMU uses 32 MiB.

**Research handoff.** Prove a stride-two update removing two contributions
and adding two with bounded intermediates, including the reseed after
a suspension and the retry at the last credit. Keep the existing request
to relate the local dispatch wait counter to the global two-job guard.

## Earlier scheduler and monitor

2026-12-15. [Zephyr workqueues](https://docs.zephyrproject.org/latest/kernel/services/threads/workqueue.html)
and [Linux 6.17 NAPI](https://docs.kernel.org/6.17/networking/napi.html#datapath-api)
informed the staged FAIR 2 quantum and explicit release counts.
`ordered_once` and `guarded_step` cover complete per-job projections and
the abstract two-job wait guard. Adaptive scheduling previously cost
23795 versus 21932 fixed four. The shared loop now costs 26492 versus
24565, a regression for both. Fixed one and two cost 29855 and 25398.
The original final-credit P veto and retry remain covered.

[Zephyr Settings](https://docs.zephyrproject.org/latest/services/storage/settings/index.html#handlers)
and [MCUboot swaps](https://docs.mcuboot.com/design.html#boot-swap-types)
informed volatile one-step monitor undo. The monitor lifecycle now costs
541988 adaptive versus 532390 fixed compact, previously 541745 versus
532161. All original runs retained 32 commits and checksum 4320.
[QEMU virt](https://www.qemu.org/docs/master/system/riscv/virt.html)
and [RISC-V counters](https://docs.riscv.org/reference/isa/v20260120/unpriv/counters.html)
support the offline observations. Small reference, adaptive, veto and
fixed compact stayed at 66504, 59380, 64283 and 58314. Earlier host-only
SmolLM2-135M-Instruct Q4_K_M hints matched 1 of 8 decisions with four
unsafe suggestions and three misses. One Luna COUNT_LT 7 proposal passed
the independent intent. No general synthesis conclusion.
