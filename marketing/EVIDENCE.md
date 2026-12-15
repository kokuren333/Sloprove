# Check Lean allocation charges and boxed heartbeat reads for PR 28

2026-12-15 · [日本語の判定書](pr/allocation.ja.md) · [Offline test](pr/allocation.py)

Reviewed the preliminary comparison, local research and RV64 contract.
Independently checked the shipping versions before editing.

- [Lean 4.36.0 mimalloc.cpp](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/runtime/mimalloc.cpp)
  lines 32–44 increment the thread counter before the size assertion and
  store the aligned request in `m_cs_sz`. Check that field and the charge.
  Reject the idea of calling the core outside its preconditions to infer
  a recoverable error or zero charge.
- [mimalloc 3.4.5 header](https://raw.githubusercontent.com/microsoft/mimalloc/v3.4.5/include/mimalloc.h)
  lines 112–113 bound small requests at 128 pointers. Its
  [allocation path](https://raw.githubusercontent.com/microsoft/mimalloc/v3.4.5/src/alloc.c)
  asserts the inclusive limit and routes larger ordinary requests separately.
  Use 1024 and 1025 on LP64. The installed header and `mi_version()` both
  report 30405, so the preliminary 2.2.4 comparison was insufficient.
  mimalloc does not specify Lean heartbeat accounting.
- [Lean IO](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/runtime/io.cpp)
  lines 904–911 convert a sampled count to Nat and consume a setter argument
  via UInt64. Measure the raw counter before and after each read, then
  compare the retained Nats after both snapshots to avoid observer charges.

## PR 28 remains open

Draft head `6b52271c71ba58d313945661bf9d9a9075ba3ec7` against
`0660c88cf34e251d14f93e3826314a8765c17309` adds one 45-line test.
The existing heartbeat trace is unchanged. Both match the public test
driver glob. No reported merge conflict. The arithmetic alone leaves the
linked session allocator and its rejection behavior open.

- `timeout 60s python3 -I -B marketing/pr/allocation.py` passed seven
  isolated cases on Linux x86_64 with the pinned Lean library. Clang
  23.1.1 folded eight RV64 wrapper calls. Nine bytes reached core size
  16, while 1025 and 1032 reached ordinary allocation at 1032. Six raw
  sizes failed the local guard. The four distinct valid core sizes cost
  one heartbeat each on the host. The 520-byte header accompanied 640
  usable bytes. Neither RV64 wrapper execution nor invalid native calls
  were tested.
- With B = 2^63 and M = 2^64 − 1, consecutive returns were (B−1, B−1),
  (B, B+1) and (M, 0). Four wrong expectations failed, including two
  missing charges invisible on the first return. Two high-word setters
  followed by allocation gave 8 and 0. Replaying the existing third-read
  example returned B+1 and left B+2.
- `timeout 60s python3 -I -B marketing/pr/publication.py` passed again.
  `timeout 60s python3 -I -B marketing/rv64-evaluation.py` passed 21
  cases. At 17 calls after profiling, cold zero-model cost 232 versus
  233 for the pair. At 48 the fault path lost 565 to 543. This gives
  no advantage over static best. Published Runtime `fa6adb4` still reports
  541952 adaptive versus 532362 fixed compact for the monitor. Product
  `7998739` describes stride-two recovery. Neither sibling was run here.
  Hold OS release. No PR execution, model run, full gate or publication.

**Runtime handoff.** Identify the exact linked session implementation.
In draft #1 at `58046ee2e38b46b333ffb008da48e09724dffb9f` against
`6799cb662e3c7ceb512a73f80b574d3d643e701b`, the limited core delegates
to a pool with an 8–4096 size check and no visible heartbeat increment.
Direct 9 and 1032 pass that check. Capture admission, charge and stop
behavior at the caller boundary. Compare both boxed reads and the third
read above on the target, separating header size from pool consumption.

## Earlier evaluations retained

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
