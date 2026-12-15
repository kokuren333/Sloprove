# Boot two RV64 tasks with a Lean selected block and optional scheduler monitor

2026-12-15. The [QEMU virt specification](https://www.qemu.org/docs/master/system/riscv/virt.html)
describes the NS16550 UART and firmware options. We boot the local ELF
with no BIOS and no network, using UART for deterministic controls.
The [RISC-V counters specification](https://docs.riscv.org/reference/isa/v20260120/unpriv/counters.html)
identifies RDINSTRET as a retired-instruction counter. Treat TCG icount
numbers as emulator measurements, not latency or energy. Compare
[Jitterbug](https://www.usenix.org/conference/osdi20/presentation/nelson)
for verified BPF JIT work. We instead limit choices to two statically
linked, exact Sloprove blocks with a dead scratch register.

Reproduce with python3 -B runtime/smoke.py. Two boots returned checksum
4320 after 32 committed batches of 256 samples. The guest loop including
dispatch and checking measured 66504 reference, 59380 adaptive, 64283
with a veto and 58314 fixed compact. Adaptive lost to fixed compact.
No inference, build, startup or serial costs included. The small image
was 2355 bytes, 6528 bytes reserved. The console image was 3394 bytes,
7584 reserved including 80 aligned BSS bytes and a 4096-byte stack
reservation. QEMU machine RAM is 32 MiB. Neither stack high water nor
real MCU fit is established. Unknown command, bad plan, live scratch,
insufficient fuel, threshold mismatch and rollback are regression cases.
Monitor off, on, off gave 0, 12, 0 events.

A local SmolLM2-135M-Instruct Q4_K_M CPU probe using runtime/hint.py
matched the prefer-replacement bit in only 1 of 8 cases. Four unsafe
suggestions conflicted with the Lean decision, three opportunities were
missed. The same tests are not a general model ranking. Separately a
server-side Luna proposal for counting samples at or below six yielded
COUNT_LT 7 and passed the pinned build contract. No general synthesis claim.

Next request to research and product: bind a bounded scheduler extension
to independently fixed intent, test cumulative costs under workload
shifts, and retain the best static baseline.
