# Sloprove OS experimental RV64 guest

Run from the repository root. Requires the pinned Lean toolchain, Python 3,
clang-21 with RV64 support, ld.lld, llvm-objcopy, llvm-nm and QEMU virt
(qemu-system-riscv64, tested on 10.2.1). No root, firmware or guest network.
The smoke test builds a temporary guest, checks linked bytes and boots it.

```sh
python3 -B runtime/smoke.py
python3 -B runtime/smoke.py --console
```

Use single keys without Enter. b runs the reference, h adapts after two
completed turns per job, v injects a late veto and retries the batch,
+ enables a scheduler monitor, - disables it, q terminates QEMU.
Try b+h-vq. The monitor counts turns entered with six or fewer turns
left per job. Two jobs each get 16 turns, so 12 events are expected.
Each command resets the jobs. Monitoring persists only within one boot.

An optional host proposer can supply **data** via SLOPROVE_POLICY.
The only accepted policy in this version is COUNT_LT 7. Try COUNT_LT 6
to see rejection before boot. The fixed independent intent is x ≤ 6.
This is a built-in extension point, not a general program loader. No model
is required. The optional host-only experiment
`python3 -B runtime/hint.py LOCAL_MODEL.gguf` requires llama-completion
on PATH. It benchmarks hints only, never feeds generated code to the guest.

## Boundaries

Emit.lean imports the existing Sloprove RV64 proof. The approved theorem
covers signed i32 inputs in the block semantics at fresh entry with dead
a1 and a two-word reference budget. low_credit relates the specification
to the intended predicate. Neither proves the C scheduler, UART, counter,
assembler, linker, emulator, model, physical hardware or full OS correct.
All tasks are fixed and cooperative in one privilege domain. No memory
isolation or persistent storage. The guest receives neither model weights
nor keys. Reversion is at batch boundaries before committing a checksum.
This is not crash recovery or general live patching.
