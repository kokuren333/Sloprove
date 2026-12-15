# Stage and revert the RV64 scheduler monitor over UART

2026-12-15. Reviewed the preliminary comparison and checked both primary
sources before editing the [guest](kernel.c).

- [Zephyr Settings handlers](https://docs.zephyrproject.org/latest/services/storage/settings/index.html#handlers)
  receive individual values through `h_set` during `settings_load()` and
  apply related values through `h_commit` after loading finishes. Separate
  add from enable so a staged proposal can be observed without changing
  a running policy. Callback ordering alone supplies no rollback here.
- [MCUboot swap types](https://docs.mcuboot.com/design.html#boot-swap-types)
  distinguish `BOOT_SWAP_TYPE_TEST` from a permanent swap. An unconfirmed
  trial leads to `BOOT_SWAP_TYPE_REVERT` on the next boot. Probe the
  immutable monitor at 6 and 7 before publishing it between runs.
  Keep one volatile undo point. There is no flash swap or reset recovery.

Reject immediate activation on input. Only the exact 15-byte add line
`a v1 COUNT_LT 7` followed by CR or LF stages an ID. A mismatch drains
to the delimiter without storing the line. The guest checks eligibility
again on enable or restoration. A failed trial leaves the prior selection
and undo point intact. Count an event only for an accepted batch, using
credit before decrement. Never replay a committed effect.

## Local results

`python3 -B runtime/smoke.py` passed on QEMU virt 10.2.1 with one hart,
TCG icount, no BIOS or NIC. Lean checked the existing block contract and
negative examples including live scratch, low fuel and malformed bytes.
Both builds checked the exact linked little-endian pair and single with
returns. Two small and three console boots passed. The [console examples](README.md)
also passed. A separate run with `SLOPROVE_POLICY="COUNT_LT 6"` exited 1
with policy refusal before boot. The coverage JSON parsed and its add
length and theorem names matched.

- Both paired traces gave 0 alerts cold, 0 staged, 12 enabled, 0 disabled,
  0 after an injected bad activation probe, 12 reverted, 12 after refusing
  threshold 6, 12 with a veto and 12 on reuse. Every run committed 32
  batches with checksum 4320. Veto at one credit left retried once using
  the reference with monitoring still enabled. The unmonitored eleven-credit
  veto also passed.
- The controls exercised unknown input, missing stage, invalid version,
  wrong operation, short input, NUL, an overlong tail containing command
  keys, redundant changes, undo in both directions and exhausted undo.
  Failed proposals preserved the available undo point.

Retired guest instructions per cold console replay, summed by the smoke
test from dispatch through final checks. Both policies used the same
monitor, probes, veto and reference recovery.

| Work | Adaptive | Fixed compact |
| --- | ---: | ---: |
| Six lifecycle commands including failure and refusal | 581 | 581 |
| Four runs off | 238412 | 234148 |
| Four runs on including reuse | 239952 | 235688 |
| One monitored veto and retry | 62311 | 61245 |
| Total | 541256 | 531662 |

Adaptive lost by 9594 instructions (1.80%). No crossover demonstrated.
Jobs restart on each run. Only monitor state persists between commands.
Totals exclude boot, UART reads and waits, output, quit, builds and inference.
These are emulator observations for fixed work. No latency, energy, MCU fit
or stack high water result. No new model run. Lean covers the block and
predicate, leaving the UART, lifecycle, recovery and cost measurements
outside the proof.

| Build | Image bytes (change) | Reserved bytes (change) | Aligned BSS |
| --- | ---: | ---: | ---: |
| Small | 2355 (0) | 6528 (0) | 64 |
| Console | 4341 (+947) | 8528 (+944) | 80 |

Reservations include alignment and 4096 stack bytes under the 16384-byte
linker cap. QEMU machine RAM stayed at 32 MiB.

**Research handoff.** For a cooperative scheduling experiment with changing
queue lengths, specify admissible batching under a fixed maximum service
gap. Prove preservation of per-job outputs and exactly-once credit accounting
before proposing a new batching transform. Compare against each eligible
fixed quantum on identical arrival traces, including switch and retry costs.

## Earlier monitor baseline

2026-12-15. [QEMU virt](https://www.qemu.org/docs/master/system/riscv/virt.html)
supplied the NS16550 UART and firmware-free boot path.
[RISC-V counters](https://docs.riscv.org/reference/isa/v20260120/unpriv/counters.html)
define RDINSTRET. Unlike [Jitterbug's BPF JIT work](https://www.usenix.org/conference/osdi20/presentation/nelson),
the guest only selects linked Sloprove blocks at fresh entry with dead a1.
The small loop again measured 66504 reference, 59380 adaptive, 64283
with veto and 58314 fixed compact. The previous console used 3394 image
bytes and 7584 reserved, and reported 0, 12, 0 alerts.

The earlier SmolLM2-135M-Instruct Q4_K_M CPU hint probe matched 1 of 8
replacement decisions, with four unsafe suggestions and three misses.
A separate development-side Luna proposal yielded COUNT_LT 7 for samples
at or below six and passed the pinned contract. Neither establishes general
model quality or synthesis correctness.
