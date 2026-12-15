# Stage and revert bounded RV64 scheduling for changing queues

2026-12-15. Reviewed the preliminary comparison and local RV64 contract.
Independently checked these primary sources before editing.

- [Zephyr workqueue threads and work item lifecycle](https://docs.zephyrproject.org/latest/kernel/services/threads/workqueue.html)
  describe FIFO processing, yielding between items and resubmission from
  a handler to do work in stages. Keep each window indivisible and inspect
  readiness between windows. Yielding alone gives no numeric bound on
  intervening commits for these two jobs.
- [Linux 6.17 NAPI datapath API](https://docs.kernel.org/6.17/networking/napi.html#datapath-api)
  caps receive work per poll. Returning the budget signals more work,
  yet completion exactly at budget needs special handling around
  `napi_complete_done()`. Keep separate release, consumption and grant
  counts. Check the exact four-window tail without a phantom dispatch.
  No interrupts, packet processing or concurrent ownership here.

## Design and scope

[FAIR 2](README.md#replay-changing-queue-depths) selects a quantum of
4, 1 or 2 for zero, one or more pending peer windows respectively.
A single ready peer window gets an earlier turn. Reject draining a queue
until empty. A late burst can become ready inside a dispatch. Every
policy yields after two intervening publications and tries the peer
first. Arrivals depend only on the global publication index. Keep the
scheduler's stage, active setting and undo point separate from the monitor.
An add line cannot enable either extension.

[Schedule.lean](Schedule.lean) proves equality of mask sums and the
independent signed intent. For any complete per-job projection of vetoes
and commits, `ordered_once` gives the exact ordered pre-credit and count
pairs and one commit per input window. `guarded_step` preserves the two-job
wait invariant from a valid state for any preference. The existing
[block proof](Emit.lean) still applies at fresh signed i32 entry with
dead a1 and source fuel two. No new instruction transform.
The proofs do not establish that C implements either model, that a
schedule terminates, or that the CLI, lifecycle, counter or timings are
correct. [Coverage and limits](coverage.json) list the separate scopes.

## Offline results

`python3 -B runtime/smoke.py` passed with Lean 4.36.0 and isolated QEMU
virt 10.2.1, one hart, TCG icount, no BIOS or NIC. Two small and eight
console boots passed. Both images contained the expected little-endian
pair and single with returns. The original live-scratch, low-fuel and
malformed controls passed. `SLOPROVE_POLICY="COUNT_LT 6"` exited 1 with
policy refusal before boot. Both documented piped console examples passed.

- The serial oracle checked each of 32 IDs, counts and dispatch markers
  against Lean window counts and a Python release schedule. A alone,
  B arriving after five publications, sustained contention after twelve
  and B's final four all ran. With monitoring on, every run reported
  twelve low-credit events, including the single reference retry at P.
  With monitoring off, zero. Reuse preserved normal costs and results.
- Missing stage, wrong version or bound, NUL and overlong input including
  command keys were refused. A failed depth-one probe after disable
  preserved the undo point. Restoration recovered the adaptive trace.
  Reverse undo, exhausted undo and independent monitor state passed.

Each policy starts from a cold console. Retired guest instructions
include monitor setup, queue setup, selection, dispatch, window checks,
monitoring, trace recording, retry and final assertions. Adaptive alone
pays for scheduler staging and activation. Each sequence runs normal,
veto and normal again. Counts of dispatches, job switches and waits
reaching two are per run.

| Policy | Setup | Normal | Veto | Reuse | Total | Dispatches | Switches | Peak gap | Waits of two |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Fixed 1 | 407 | 8793 | 8874 | 8793 | 26867 | 32 | 23 | 1 | 0 |
| Fixed 2 | 407 | 7401 | 7482 | 7401 | 22691 | 16 | 11 | 2 | 9 |
| Fixed 4 | 407 | 7148 | 7229 | 7148 | 21932 | 13 | 11 | 2 | 9 |
| Adaptive | 1103 | 7535 | 7622 | 7535 | 23795 | 15 | 13 | 2 | 7 |

Adaptive lost to fixed four by **1863 instructions (8.49%)**. Even on
reuse it lost by 387. Two fewer waits reached the limit, with the same
peak. No instruction crossover. Separately, disable, failed activation
and restore cost 63, 121 and 465. The comparison excludes those extra
operator tests, boot, UART reads, waits, response formatting, quit,
host build and oracle work. No wall-time, energy or MCU fit conclusion.
No model run or full repository gate in this lane.

| Build | Image bytes (change) | Reserved bytes (change) | Aligned BSS |
| --- | ---: | ---: | ---: |
| Small | 2355 (0) | 6528 (0) | 64 |
| Console | 7536 (+3195) | 11840 (+3312) | 208 |

The linker caps reservations including alignment and 4096 stack bytes
at 16384. Stack high water is unknown. QEMU uses 32 MiB.

**Research handoff.** Prove that the two FIFO cursors and local wait
reset at dispatch refine the global wait guard, including arrivals at
the last grant and a private retry. Before adding a transform that reuses
overlapping work, prove that dropping the outgoing sample and adding
the incoming sample preserves each signed eight-sample count and that
veto leaves the cached count and cursor unchanged.

## Earlier monitor and baseline

2026-12-15. [Zephyr Settings](https://docs.zephyrproject.org/latest/services/storage/settings/index.html#handlers)
separates loading from commit. [MCUboot test swaps](https://docs.mcuboot.com/design.html#boot-swap-types)
inspired trial then revert. The monitor retains a volatile one-step undo,
with no flash or reset recovery. Previously the paired monitor lifecycle
cost 541256 adaptive versus 531662 fixed compact, a loss of 9594. This
build measured 541745 versus 532161, a loss of 9584. Every original run
still published 32 turns with checksum 4320. The previous console occupied
4341 image bytes and reserved 8528.

[QEMU virt](https://www.qemu.org/docs/master/system/riscv/virt.html) and
[RISC-V counters](https://docs.riscv.org/reference/isa/v20260120/unpriv/counters.html)
support the firmware-free UART replay and RDINSTRET observations. The
small loop still measured 66504 reference, 59380 adaptive, 64283 with veto
and 58314 fixed compact. An earlier development-side SmolLM2-135M-Instruct
Q4_K_M hint probe matched 1 of 8 decisions, with four unsafe suggestions
and three misses. One Luna COUNT_LT 7 proposal passed the separate intent.
Neither establishes general model quality or synthesis correctness.
