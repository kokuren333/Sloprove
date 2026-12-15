# Verify ordered RV64 predicate bytes and recover stale rolling windows

2026-12-15. Reviewed the preliminary comparison, local recompilation
research, RV64 contract and prior runtime results. Independently checked
two primary sources before editing.

- [SQLite window functions §5](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  passes the oldest row's arguments to `xInverse`. After the first
  two results of 9 and 12, removing 4 and adding 8 gives 16. `xValue`
  leaves the context intact. Keep the exact departing contribution
  until its successor passes private validation. SQLite supplies the
  departing arguments. Our guest can avoid reevaluating them by storing
  predicate results in order.
- [Linux 5.18 circular buffers](https://docs.kernel.org/5.18/core-api/circular-buffers.html)
  describes power-of-two indexing and warns that a multi-item advance
  can split at wraparound. SQLite specifies the arithmetic, Linux the
  storage problem. For eight one-bit entries, shift the oldest out of
  bit zero and append at bit seven, twice in order for stride two.
  A separate seed flag encoded in the position lets us use all eight
  bits. No concurrent producer, spare slot or memory barriers here.
  Neither source establishes guest recovery or instruction savings.

## Decision and proof boundary

Keep fixed `e` and adaptive `r` as count-only controls. Add fixed `k`
and enabled `n` under the existing ROLL 8 contract. Each hit needs one
or two fresh compact calls for incoming signed bytes. Each full seed
still uses eight. Reject population alone as an integrity check. Validate
the proposed count and order against all eight direct comparisons on
tracked windows. On mismatch retry the count once with eight reference
pair calls. Require equality before any public effect. Store the byte
rebuilt from the accepted samples. Suspension clears the affected byte,
disable clears both, and restore starts cold. Activation also probes
255→127→191 with incoming 7 then 6. No new executable proposal.

In [Schedule.lean](Schedule.lean), `packed_spec` relates the independent
ordered encoding to the alert sum and bounds it by two to the window
length, exclusive. `packed_snoc` and `push_exact` prove the update and
subtraction bounds. `push_block` and `push_two_blocks` use Sloprove
`exec_emit` for one or two signed incoming bytes, given an exact previous
encoding and seven or six shared samples. `change_byteOK` and
`publish_byteOK` extend the two-job invariant to ordered bytes and
zero invalid entries, assuming immutable windows, available credit and
supplied trial results. `stale_retry` covers a veto at equal count.
The concrete C representation, caller, CLI, dispatcher, transition
timing, emulator and costs remain outside these proofs. No sibling
implementation imported. See [coverage and limits](coverage.json).

## Offline checks

Two runs of `python3 -B runtime/smoke.py` passed with identical stdout
hashes. Each booted two small and 53 console instances under QEMU virt
10.2.1 TCG icount, one hart, 32 MiB RAM, no BIOS or NIC. Lean 4.36.0
with warnings as errors and clang 21.1.8. All 32 listed theorem names
matched declarations. The linked little-endian blocks with returns,
live scratch, low fuel, malformed and wrong threshold controls passed.
`SLOPROVE_POLICY='COUNT_LT 6'` exited 1 before boot.

- All 564 rolling commands per suite matched the Lean full counts
  and Python release oracle. Both [piped lifecycle examples](README.md#change-roll-8-while-both-jobs-are-running)
  also passed separately. The original `l6` and new `l9` retained
  `slides=254,65024 doubles=63488,398`, one retry at P returning 3,
  32 publications, 12 low-credit events and peak wait two.
- The guest cleared both caches at 12, preserved undo on the failed
  trial at 14 and consumed it at 16. A seeded at K and B at g before
  reuse. A second undo was refused. Fixed `l8` and `l4` preserved
  the trace with `slides=510,65024 doubles=65024,510`.
- In `ls` swapping retained bits 5 and 7 in A's private B copy changed
  127 to 223, both population seven. C proposed 111 instead of 63,
  both population six. Lean checked this fixture. Both serial trials
  recovered with exactly one C retry and unchanged public records.
  Each cost 8992 including fault injection, 142 above clean `ln`.
  Inactive `ls`, `ps`, `lS` and digit 7 were refused.

## Costs and limits

Retired instructions from separate cold boots per policy. Each total
includes setup and clean, P error, clean. Monitor setup costs 326 + 112.
Adaptive plans also pay 241 + 380 for rolling setup. The matched `l`
controls yield at 12. Uninterrupted `p` changes global order while
preserving per-job work.

| Policy | Setup | Clean l | P error l | Total l | Total p |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full f | 438 | 7533 | 7599 | 23103 | 22845 |
| A a | 438 | 7492 | 7558 | 22980 | 22722 |
| B b | 438 | 7525 | 7591 | 23079 | 22821 |
| Both i | 438 | 7482 | 7548 | 22950 | 22692 |
| Both strides e | 438 | 7334 | 7400 | 22506 | 22248 |
| Fixed bytes k | 438 | 7958 | 8024 | 24378 | 24120 |
| Adaptive w | 1059 | 8525 | 8591 | 26700 | — |
| Adaptive r | 1059 | 8300 | 8366 | 26025 | — |
| Adaptive bytes n | 1059 | 8850 | 8916 | 27675 | — |

**Fixed e won.** The masks imply 98 compact window calls on `ln`
versus 132 on `lr`, excluding monitoring and trials. Fixed `lk`
uses 61 versus 106 on `le`. The extra checks and cache work outweighed
those savings. Building the byte even on count-only paths initially
raised `pe` to 8255. Restricting it to tracked byte modes brought `pe`
to 7248. The final n deficit against matched e was 5169, comprising
621 setup plus three times 1516. Of each 1516, 105 went to disable,
333 to the failed trial and 411 to restore. The remaining 667 includes
dispatch checks, instrumentation and changed window work. P added 66
including decoding and retry. Uninterrupted e led lifecycle n by 5427.

No crossover for n against the best fixed policy through 16 p replays.
The gap grew from 1253 to 10733. On six profiles with H errors n cost
139071 versus 126414 for e. Including jumps with P errors gave 163158
versus 149097. Full won uniform doubles at 7223 clean versus 7369 for
e and 7843 for k. Fixed quantum four still won scheduling at 21293
versus 23135 adaptive. Monitor lifecycle cost 541908 adaptive versus
532317 fixed compact.

| Build | Image bytes | Aligned BSS | Alignment | Reserved with 4096 stack | Headroom |
| --- | ---: | ---: | ---: | ---: | ---: |
| Small | 2355 | 64 | 13 | 6528 | 9856 |
| Console | 10510 | 240 | 2 | 14848 | 1536 |

Sharing the console UART output loop across labels helped reduce the
image by 1192 bytes overall and reservation by 1200. Each cache grew
from four to five bytes on the stack. Clang `-fstack-usage` reported
static frames of 160 for kernel, 432 for run_queues and 224 for change.
Peak stack and physical fit remain unknown. Command totals include
parsing, dispatch, checks, retries, reuse, monitoring, trace writes
and final assertions. Exclude boot, UART reads and waits, response
formatting, quit, host build and oracles. No elapsed-time, hardware,
energy or general speed claim. No model run, full gate, commit or
deployment. Keep this option experimental and hold release.

**Research handoff.** Prove a packed signed-byte comparison that returns
both the ordered byte and count for eight samples with no cross-byte
carry, including −128, 6, 7 and 127. Specify RV64 alignment and fresh
scratch requirements before proposing a new transform. Runtime can
then compare a cheaper independent check against the same fixed e and
the equal-population veto.

## Earlier results retained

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
