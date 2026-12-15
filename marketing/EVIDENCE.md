# Measure RV64 cold and warm instruction costs with rollback in isolated QEMU

2026-12-15 · [日本語の判定書](os-evaluation.ja.md) · [Lean fixture](RV64Evaluation.lean) · [Offline replay](rv64-evaluation.py)

Reviewed the preliminary comparison, the local research notes and the RV64 contract before editing. Independently checked the following primary sources.

- [RISC-V Integer ISA v2.1 §§1.1.4.1–2](https://docs.riscv.org/reference/isa/unpriv/rv32.html) defines signed SLT and SLTI, including sign extension of the immediate. [RV64I §3.1.2](https://docs.riscv.org/reference/isa/unpriv/rv64.html) specifies the sign-extended i32 register convention. Load inputs with LW and compare both 64-bit registers. At x=7 a valid SLTI with immediate 8 produces 1. Reject it by regenerating the entire offer from the original pair.
- [QEMU TCG plugins, Instructions](https://www.qemu.org/docs/master/devel/tcg-plugins.html) describes callbacks before completion and translations that may never run. The ISA determines values while these events alone cannot establish completion. Reject translation counts. Compare the guest's final records, cursor and minstret deltas with independent expectations. [TCG icount](https://www.qemu.org/docs/master/devel/tcg-icount.html) counts instructions without cycle accuracy. Keep elapsed host costs separate.

## Release decision and experiment

Hold both OS releases. Public branch lookup found no `runtime/sloprove`. The supplied `c42b5d6` is unconfirmed. Checked public `product/sloprove` at `ae953187c1630d59941ff18e5390d70be3257842`, its evidence and seven commits since `784b88f`. The RV64 source blob matches Marketing `aa411ae`. No OS boot and recovery result was established there. These tests use the independent Marketing checkout.

- `LEAN_PATH=.lake/build/lib/lean lean -DwarningAsError=true --run marketing/RV64Evaluation.lean` passed on Lean 4.36.0. Typed Mask through VM encoding and lifting gave the exact 8-byte pair and 4-byte single with budgets 2 and 1. Six signed inputs agreed. Only proposal 3 of 6 matched. Live scratch kept the pair, low fuel and malformed input refused execution, unknown and wrong offers fell back to deterministic selection. Both length controls failed admission as expected.
- `python3 -I -B marketing/rv64-evaluation.py` passed twice with Python 3.14.4 and QEMU 10.2.1 after correcting a backward JAL encoding that caused an initial timeout. Across 42 boots all 1,740 committed records, final cursors and counter intervals matched. Fourteen injected failures recovered from the original input before committing, with the pair retained on the warm pass.
- After six profiling calls the zero-model path tied at 16 further calls (223 instructions each), then used 232 versus 233 at 17. Warm reuse used 11 versus 12 at one call. At 48 the fault path used 565 versus 543 cold and tied warm. Dispatch, checks, recording and retries are included in the guest interval. Code grew from 200 to 296 bytes at 48. The largest record area used 1,664 bytes within 32 MiB guest RAM. The two shared Lean and validation runs took 593,980 and 618,831 microseconds. Replay including startup and readback ranged from 34,158 to 48,745 microseconds. No end-to-end speed conclusion.
- A separate repeat matched all 21 rows and code sizes in the Japanese report. `git diff --check -- marketing`, relative links and the title check passed. Existing proofs concern the restricted block semantics. Fixed guest code, caller, host glue, counters and single-slot recovery are empirical. No OS scheduler, persisted cache, general fault handling, LLM run, full verification gate or publication. The Wasm demo is unchanged.

**Runtime handoff.** Replay the six inputs at 16, 17 and 48 additional calls in a published isolated boot with bounded cooperative scheduling. Record selected entry, actual completed calls, one commit per input, invalidation after a veto, peak RAM and full baseline versus optimized costs. Product should pin that revision and include image size and host checks in its launcher report. After integration, use the existing RV64.Link caller contract for a second workload.

## Earlier evaluations retained

2026-12-15 · [Crossing](retro-harness-evaluation.ja.md) at `aa411ae` used a fourth move to distinguish three revisions. Pairwise agreement missed 5 of 35 stale pairs, expected positions missed none. The earlier saved-route check found 13 walls breaking a route to cell 63 without changing distance. The rule replay appendix retains the 484-case sweep. No engine or human trial.

2026-12-15 · [ROM Lab](rom-lab-evaluation.ja.md) at `7e399e2` checked 196,608 synthetic byte cases and 18 refusals. Empty audio could pass equality. Browser trial pending. [Wasm](wasm-evaluation.ja.md) at `9df6d43` distinguished fuel 4 and 5 for identical valid 34-byte modules. The [demo](wasm-evaluation.sh) depends on local source order and formatting. No general Wasm guarantee.
