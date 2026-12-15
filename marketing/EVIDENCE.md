# Distinguish QEMU entry traces from RV64 guest effects for PR 1

2026-12-15 · [日本語の判定書](pr/entry.ja.md) · [Independent test](pr/entry.py)

Reviewed the preliminary literature comparison, local research, RV64
contract and prior PR checks. Independently checked both sources.

- [QEMU 10.2.1 cpu-exec.c](https://raw.githubusercontent.com/qemu/qemu/v10.2.1/accel/tcg/cpu-exec.c)
  lines 395–440 log before dispatch and can restore the PC of a block
  that never started. Lines 841–859 cap the refill at 65535. Keep
  stop events and enter a six-instruction block after 65525 or 65533
  instructions. [Direct chaining](https://www.qemu.org/docs/master/devel/tcg.html#direct-block-chaining)
  can also bypass the main loop. Compare exec with exec,nochain.
- [RISC-V 20260120 RV32I §§1.1.5–6](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
  specifies BNE on unequal registers and naturally aligned word accesses.
  Use an aligned LW, increment and SW on a separate page, then branch
  back for real revisits. Reload the count for UART. This measures a
  guest effect independent of the dispatch log, limited to one hart
  and completed stores. Reject inferring initialization count from
  trace cardinality or subtracting stops from the total.

## PR 1 remains open

Public Draft head `58046ee2e38b46b333ffb008da48e09724dffb9f` against
`6799cb662e3c7ceb512a73f80b574d3d643e701b` differs from the handoff
in base SHA. No reported conflict. The public board checks entry PC
presence. Only that condition was compared with independent fixtures.

- `timeout 60s python3 -I -B marketing/pr/entry.py` passed 108 foreground
  QEMU 10.2.1 boots. All eight application bytes per boot matched for
  the actual Lean 4.36.0 pair and single. Presence missed all 36 forced
  reentries. Two Trace lines accompanied one, two or four stores.
  With icount at the later boundary all six boots logged Trace, stop,
  Trace for one store. Hold these as inconclusive. Without chaining
  four visits produced four traces. Nine altered observations including
  timeout, exit and UART errors were refused. No PR code was run.
- `timeout 60s python3 -I -B marketing/rv64-evaluation.py` passed 21
  cases. Cold at 17 after profiling was 232 versus 233 for the pair.
  Fault at 48 lost 565 to 543. No static-best advantage established.
- OS hold. Published Runtime `42a32791` reports adaptive n at 27675
  versus fixed e at 22506 instructions on matched l. Product `79987392`
  reports 171 versus fixed 166 modeled units for the enabled sample.
  Different measures. Neither sibling was imported or run. No model
  trial, full verification gate or publication.

**Runtime handoff.** Preserve ELF and UART checks on the original
image. Flag duplicates and stops. In a separate diagnostic build record
entry before initialization can clear the counter and count READY
separately. Repeat the same input with both clocks and chaining settings.
The original duplicate, receiver coverage and runtime semantics remain
unresolved. Lean block proofs do not cover these observations.

## Earlier evaluations retained

2026-12-15 · [PR 28](pr/allocation.ja.md) at `6b52271c` on `0660c88c`
added 45 lines and preserved the heartbeat trace. The [host test](pr/allocation.py)
passed seven cases. Nine bytes rounded to 16. With B = 2^63, M = 2^64 − 1,
boxed reads returned (B, B+1) and (M, 0). Four wrong expectations failed.
The linked session allocator, refusal charges and limited pool need target
checks. The host small allocator charged once for each valid core size.

2026-12-15 · [PR 24](pr/publication.ja.md) at `8582fab2` on the same
base as #28 retained 485 lines and added 45. Conflict cleanup confirmed.
The [host test](pr/publication.py) saw one initializer per shared cell.
Two of four split-cell controls escaped return-only comparison. Generated
C marked end before testing success. Only success dispatched. The linked
guest, lock contention and post-lock reread remain unobserved.

2026-12-15 · [RV64](os-evaluation.ja.md) at `744b7d6` used
[typed Mask, VM and RV64](RV64Evaluation.lean) with signed inputs, live
scratch, low fuel and malformed or wrong offers. One of six offers matched.
The [offline replay](rv64-evaluation.py) matched 1,740 records over 42
boots with 14 recoveries. Against the pair, six profiling calls plus 16
more tied cold, 17 won by one instruction. Warm reuse saved one per call.
At 48 the fault path cost 565 versus 543 cold and tied warm. The proof
covers restricted block semantics. The caller, emulator, recovery and
timing remain empirical. The [Wasm demo](wasm-evaluation.sh) is unchanged.

2026-12-15 · [Crossing](retro-harness-evaluation.ja.md) at `aa411ae` used a fourth move to distinguish three revisions. Pairwise agreement missed 5 of 35 stale pairs, expected positions missed none. The earlier saved-route check found 13 walls breaking a route to cell 63 without changing distance. The rule replay appendix retains the 484-case sweep. No engine or human trial.

2026-12-15 · [ROM Lab](rom-lab-evaluation.ja.md) at `7e399e2` checked 196,608 synthetic byte cases and 18 refusals. Empty audio could pass equality. Browser trial pending. [Wasm](wasm-evaluation.ja.md) at `9df6d43` distinguished fuel 4 and 5 for identical valid 34-byte modules. The [demo](wasm-evaluation.sh) depends on local source order and formatting. No general Wasm guarantee.
