# Check Lean cold publication and distinguish initialization markers for PR 24

2026-12-15 · [日本語の判定書](pr/publication.ja.md) · [Independent test](pr/publication.py)

Reviewed the preliminary comparison and local research notes before editing.
Two primary references changed the test design.

- [Lean 4.36.0 object.cpp](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/runtime/object.cpp)
  locks and rereads state in `lean_usize_once_cold` and `lean_obj_once_cold`.
  The latter marks the result persistent before publishing state 1. Call
  the cold functions twice directly to exercise the already published case.
  A second call via the inline wrapper could skip this path entirely.
- [C++ draft §32.6.7.2](https://eel.is/c%2B%2Bdraft/thread.once.callonce)
  orders active calls and permits exceptional executions before the sole
  returning active call. Passive executions observe its completion. Count
  callbacks even for equal results. This contract supplies no retry rule for
  a Lean module returning an IO error. Test the module entry separately.
- [Lean 4.36.0 EmitC](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Lean/Compiler/LCNF/EmitC.lean)
  emits `lean_io_mark_end_initialization` before the first result check.
  Track end, success test and actual dispatch as distinct events.

## PR 24 remains open

Public head `8582fab2beec6e7cccde46a5456be878c78b0bd6` retained all 485
lines of `tests/SessionRV64Boundary.lean` from base
`0660c88cf34e251d14f93e3826314a8765c17309`. The 45 appended lines match
the earlier submission. Conflict cleanup is confirmed. The runtime link
is still missing. In draft #1 at `58046ee2e38b46b333ffb008da48e09724dffb9f`,
`kernel/rv64/limited.c` requires state zero on cold entry. A second cold
call would halt. In `boot.c` the normal path checks success before marking
end and the LIMITED build omits the marker. These are source observations.

- `timeout 60s python3 -I -B marketing/pr/publication.py` passed on Linux
  x86_64 with the pinned Lean shared library, Python 3.14.4 and Clang 23.1.1.
  Both APIs called the initializer once with state 0 and lock 1. Each return
  showed state 1, lock 0 and word 7. Four split-token controls forced duplicate
  callbacks. Two escaped return-only comparison. These controls lose the
  first publication by consulting a fresh cell. No lock implementation
  was modified. The second internal load and concurrent contention were
  not observed.
- Clang folded the actual C main emitted for our RV64 fixture with two
  injected result values. Both paths marked end before testing success.
  Only success reached the body. The failure branch returned 1. This was
  static inspection with stand-ins, without executing a guest or PR code.
- `python3 -I -B marketing/rv64-evaluation.py` passed all 21 independent
  QEMU cases again. The [release assessment](os-evaluation.ja.md) now
  separates those runs from published Runtime `6306d11` and Product
  `44bbb40`. Summing Runtime's four cost rows gives 541,256 adaptive versus
  531,662 fixed compact. Hold release. No sibling code run, model evaluation,
  full gate or publication.
- `git diff --check -- marketing`, the title format, whitespace in the new
  files and 20 local documentation links passed.

**Runtime handoff.** Pin the linked target and entry flags. For a shared
cell capture both callers' lock, post-lock read, publication and release
with an equal-value missing-recheck control. Record marker and dispatch
on fresh failed and successful boots separately. #28 at
`6b52271c71ba58d313945661bf9d9a9075ba3ec7` on the same base now adds
`tests/SessionRV64Allocation.lean` separately. Actual invalid allocation
and boxed heartbeat comparisons remain pending.

## Earlier evaluations retained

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
