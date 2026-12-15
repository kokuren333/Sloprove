# Sloprove OS experimental RV64 guest

Run from the repository root with the pinned Lean toolchain, Python 3,
clang-21 with RV64 support, ld.lld, llvm-objcopy, llvm-nm and QEMU virt
(qemu-system-riscv64, tested on 10.2.1). No root, guest firmware, model
or guest network required. The smoke test builds both temporary images,
checks the linked blocks and boots them.

```sh
python3 -B runtime/smoke.py
python3 -B runtime/smoke.py --console
```

## Try the scheduler monitor

In the console, type `a v1 COUNT_LT 7` and press Enter. Then type
`h+h-h!hrfvq` one key at a time without Enter. The six runs report
`low=0, 12, 0, 0, 12, 12`. Each run commits 32 batches with checksum 4320.
For a noninteractive replay including a cold reference run and a refusal, use

```sh
printf 'ba v1 COUNT_LT 7\nh+h-h!hrfa v1 COUNT_LT 6\nvq' | python3 -B runtime/smoke.py --console
```

| UART input | Effect |
| --- | --- |
| `a v1 COUNT_LT 7` then CR or LF | Stage the only approved monitor. Leave active state and undo history unchanged. |
| `+` | Enable the staged monitor after checking eligibility and probing 6 and 7. |
| `-` | Disable monitoring. Keep the staged option for reuse. |
| `r` | Restore the previous on/off setting once. Recheck before restoring on. |
| `!` | Try enabling with an injected bad probe. Preserve active state and undo history. |
| `b`, `h`, `f` | Run reference, adaptive after two turns per job, or fixed compact from entry. |
| `v`, `V` | Run adaptive or fixed compact with one late batch veto and reference retry. |
| `q` | Terminate QEMU. |

The add line is exactly 15 ASCII bytes before CR or LF. After `a` the
console waits for the delimiter even on mismatch. It discards malformed
tails in constant space with bounded work per byte. Only the accepted
ID survives. Single keys are local operator controls. Never pipe model
output into the console. Missing stages, redundant changes and empty
undo requests are refused. Responses show `active`, `staged` and whether
`undo` is available. All three slots start empty on each cold boot.

Two cooperative jobs each get 16 turns of 256 signed samples from −128
through 127. Each run resets jobs and counts. The monitor counts turns
entered with six or fewer credits left per job. It reads pre-commit credit
only after accepting the batch. A veto discards the tentative sum and
restores the affected job's reference plan. It leaves the independently
selected monitor in place. The veto targets job zero at one remaining
credit when monitored and eleven otherwise.

An optional host proposer can supply the policy body via `SLOPROVE_POLICY`
(up to 32 ASCII bytes, only `COUNT_LT 7` accepted). The independent intent
is x ≤ 6. The build refuses `COUNT_LT 6` before boot. The optional host-only
experiment `python3 -B runtime/hint.py LOCAL_MODEL.gguf` requires
llama-completion on PATH. It benchmarks hints only.

## Boundaries

The linker caps the image plus aligned BSS and a 4096-byte stack reservation
at 16384 bytes. QEMU uses one hart and 32 MiB RAM. No allocator, isolation,
persistent storage or reset recovery. The guest receives no model, keys
or code updates. Stack high water and physical MCU fit are unknown.

Emit.lean imports the existing Sloprove RV64 proof. The approved theorem
covers signed i32 inputs in the block semantics at fresh entry with dead
a1 and a two-word reference budget. low_credit relates the specification
to the intended predicate. Neither proves the C scheduler, monitor lifecycle,
UART, counter, assembler, linker, emulator, model, hardware or full OS correct.

Boot counters cover job setup through the scheduling loop. UART `retired`
also includes command dispatch, parsing, checks through final assertions
and any retries. It excludes UART input waits and response formatting.
[Evidence](EVIDENCE.md) compares matching command sequences under QEMU.
