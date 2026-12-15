# Replay staged FAIR 2 scheduling and private rollback across two RV64 alert queues

2026-12-15 · [Launcher](os/FAIR.md) · [Interchange fixture](os/os1.json)

Reviewed the preliminary comparison, local recompilation research and
RV64 contract before editing. Independently checked two primary sources.

- [Zephyr workqueue control](https://docs.zephyrproject.org/latest/kernel/services/threads/workqueue.html#defining-and-controlling-a-workqueue)
  allows worker resubmission during `k_work_queue_drain()` while blocking
  other submissions. A delayed submission can silently fail while
  plugged. `k_work_queue_unplug()` lifts the block. Keep arrivals outside
  the extension slot so a disable or revert preserves pending work.
- [Linux 6.17 NAPI datapath](https://docs.kernel.org/6.17/networking/napi.html#datapath-api)
  limits receive work per poll. Returning the full budget asks for
  another poll. Exact completion requires deferring `napi_complete_done()`
  or returning one less. Track actual consumption and queue exhaustion
  separately. Test two four-sample grants with no extra dispatch.

Zephyr controls admission during a transition while NAPI resolves
completion at a budget boundary. Neither establishes FIFO recovery or
a numerical wait bound here. Use global publication counts for arrivals
and operator actions. Rejected a dispatch clock because changing a
grant would move arrivals relative to useful work.

## Results

`python3 -B product/smoke.py` passed on Python 3.14.4 and Lean 4.36.0,
including prior checks. The typed COUNT_LT proposal passed the existing
VM round trip, `RV64.recompile` and both execution traces. A stale
generation, COOP, malformed bytes, excessive size, FAIR 1 and FAIR 3
fell back. Cut 8 failed even on six matching outputs. Invalid release
and lifecycle sequences failed before staging.

Both FIFOs published `111100` once each in order. The fixture exercised
grants 4, 1 and 2, two activations, a guard stop on a mid-grant
arrival and an empty slot after revert. All 12 veto locations recovered.
At A:3 the retry retained index 3 at global tick 4, charged 21 block
steps in total and completed with 13 attempts for 12 publications.
The maximum fixture reached 129 attempts and 258 steps on the pair.
Tests reconstructed waits and releases independently for every row.

| Same arrivals | Trial units | Best fixed units | Excess |
| --- | ---: | ---: | ---: |
| No proposal, fixed 2 | 71 | 65 | 6 |
| Add, enable, disable, enable, revert | 91 | 65 | 26 |
| Same with veto A:3 | 101 | 81 | 20 |
| Active throughout | 73 | 65 | 8 |
| Active throughout with veto A:3 | 86 | 81 | 5 |

The separate continuous trial used `0add,0enable,12revert`. Even with
four dispatches matching fixed compact 4, it paid one proposal check,
three transitions and four decisions. With controls `-` a valid offer
gave zero activations and cost 72 without veto. All eight fixed rows
share the two-commit guard and recovery rule. These equal-weight
[operation counts](os/FAIR.md#comparison-and-bounds) show no advantage
on this workload. Only block steps measure modeled instructions.

Ran the launcher example with GNU time including temporary imports,
Lean checks, replay and output. Single observations without offer, with
synthetic offer and with veto A:3 gave exits 0, 0 and 1, elapsed 11.84,
11.85 and 11.69 s and peak RSS 661068, 654728 and 651664 KiB. Invalid
veto A:6 gave exit 2 with no plan. Both blocks total 12 bytes and the
shared packed input is at most 256 bytes. No guest image, RAM or speed
measurement, boot, persistent reuse, model inference or full gate.
Only the restricted fresh block has the cited proof.

**Runtime handoff.** The supplied `f0148210` summary informed the grant
table. This local os1 profile treats peer depth as ready samples and
each sample as one publication. Wire compatibility and window semantics
remain unconfirmed. Replay the pinned releases and A:3 veto in isolation,
check both cursors before retry and compare full retired instructions,
image bytes and peak RAM against guarded fixed 4. Research should prove
the two-queue wait invariant with a last-grant arrival and private retry
before extending guarantees beyond individual blocks.

## Earlier single stream replay

2026-12-15 · [COOP](os/APP.md) · [Zephyr scheduling](https://docs.zephyrproject.org/latest/kernel/services/scheduling/index.html)
allows immediate resumption after `k_yield()` without eligible peers.
[Linux sched_ext](https://docs.kernel.org/7.1/scheduler/sched-ext.html)
separates `enable_seq` from current state and restores fair scheduling
on failures. Track activations and actual service separately. All 1,792
small replays matched independent wait and endpoint checks. COOP lost
38 to 30 units on six samples and 47 to 39 with veto 3. On alternating
eight-ready and eight-quiet bursts over 64 samples, delay 1 won 402
to 417 while delay 2 lost 354 to 321. Equal event weights can change
the result. The earlier host examples took 12.29–12.82 s including
builds. No guest gain established.

## Earlier offline RV64 planner

2026-12-15 · [rv1](os/README.md) · [Fixture](os/contract.json).
The [ISA](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
defines signed comparisons. [Peek §§4.1–4.2](https://sandcat.cs.washington.edu/web/papers/peek-mullen-pldi16.pdf#page=5)
checks live outputs after dataflow analysis. Here the caller supplies
a1 liveness. Require full task, bytes and assigned fuel equality. The
20 Wasm and 38 planner invocations passed, including live scratch,
low fuel and rollback. Both launcher examples selected `13257500`
at fuel 1 with dead a1. All 128 RV64 test rows ran. No caller proof,
persistent cache or guest timings.

## Earlier Crossing saved solutions

2026-12-15 · [Replay guide](retro/README.md#check-a-saved-solution).
[JSoko](https://jsokoapplet.sourceforge.io/help/level-menu.html) can export
a partial history. [NetworkX 3.7](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.shortest_paths.generic.all_shortest_paths.html)
enumerates shortest simple paths. Accept revisits and check the supplied
1–256 letters from the start through first victory. With wall 8, `RD`
still won and `DR` failed immediately across JSON, PCK and GBA.
The retro smoke test, guide and 174,592 independent short walks passed,
as did the earlier optimizer and NES smoke checks. No engine or hardware
claim. The prior request covered first failure and first victory.

## Earlier Crossing comparison replay

2026-12-15 · The earlier check covered one generated route of at most
63 steps and skipped changed endpoints with `valid: null`.

- [NetworkX 3.7 is_path](https://networkx.org/documentation/stable/_modules/networkx/classes/function.html#is_path)
  applies `all` to adjacency checks over consecutive node pairs. Its Boolean
  result gives neither a failure location nor a required destination. Use
  the old route in traversal order and report the first blocked target,
  even when another edited wall has a lower cell index.
- [Godot 4.3 AStarGrid2D](https://docs.godotengine.org/en/4.3/classes/class_astargrid2d.html)
  uses `DIAGONAL_MODE_NEVER` for orthogonal paths. `get_id_path` searches
  for an ordered path and can return a closest reachable endpoint with
  `allow_partial_path=true` (default false). A fresh search can bypass a
  newly blocked step. Require the original route to reach the same goal.

All nine format pairs passed. `RR` hit cell 1 while `DRRU` still worked.
Two added walls blocked the old route at 61 before 53. An independent
walk matched all 692,040 ordered pairs of connected 3×3 corner boards
sharing endpoints, with 579,136 successes and 112,904 blocks. The earlier
proof request covered the first new wall on a generated route.

## Earlier Crossing comparison

2026-12-15 · [Git diff](https://git-scm.com/docs/git-diff) uses two paths
with `--no-index` and exits 1 for differences. [OpenBSD cmp](https://man.openbsd.org/cmp.1)
lists one-based byte positions with `-l`. Compare decoded cells by zero-based
index instead, separate endpoint edits and reserve exit 1 for refusals.
The original tests covered 64 simultaneous changes, move deltas of ±2 and
128 individual cell edits in both directions. Opening index 3 changed
only byte 774 in one-based `cmp` output. The prior proof request concerned
enumerating exactly the unequal cells once each in ascending order.

## Earlier Crossing route inspection

2026-12-15 · [Godot 4.3 AStarGrid2D](https://docs.godotengine.org/en/4.3/classes/class_astargrid2d.html)
allows diagonals by default. A host should use `DIAGONAL_MODE_NEVER`
and disable partial paths.
[NetworkX shortest_path_length](https://networkx.org/documentation/stable/_modules/networkx/algorithms/shortest_paths/generic.html)
counts edges for unweighted pairs. The shared breadth-first search
visits at most 64 cells in left, right, up, down neighbor order.
Inspection matched across formats. An independent 3×3 Floyd–Warshall
sweep checked 6,792 routes and 2,424 disconnected pairs with all other
cells blocked. The prior research request covered replay soundness
for up to 63 steps, leaving optimality open.

## Earlier Crossing round trip

2026-12-15 · [Godot 4.3 PCKPacker](https://github.com/godotengine/godot/blob/4.3-stable/core/io/pck_packer.cpp)
pads paths to four bytes and data to 32 by default.
[PackedSourcePCK](https://github.com/godotengine/godot/blob/4.3-stable/core/io/file_access_pack.cpp)
adds the data base to entry offsets. Reconstruct the complete one-entry
format 2 envelope including MD5 and padding. Store only canonical board
JSON and rebuild from source. [gbafix](https://github.com/devkitPro/gba-tools/blob/master/src/gbafix.c)
covers only 0xA0–0xBC in the header complement calculation. Compare all
958 fixed bytes instead. [mGBA recognition](https://github.com/mgba-emu/mgba/blob/0.10.5/src/gba/gba.c)
does not establish BIOS boot. The blank-logo sample targets direct entry.

The earlier 1,024 → 352 → 1,024 byte round trip preserved both formats.
All 4,032 ordered open-board endpoint pairs round-tripped and single-bit
changes at each fixed position were refused. Local instruction checks
covered the generated sample only. A separate proof request covered
66-byte record recovery and isolating cell edits to offset 2 + i.

## Earlier NES inspector

2026-12-15 · [JSNES](https://raw.githubusercontent.com/bfirsh/jsnes/master/src/rom.js)
can leave short banks zero-filled and drops the upper mapper nibble on
dirty legacy headers. [FCEUX](https://fceux.com/web/help/InesHeaderEditor.html)
allows header edits and warns they may break loading. The
[offline inspector](nes/README.md) reads 16 header bytes and file size,
requires exact mapper 0 layout and declines repair. The earlier flag sweep
accepted only byte 6 values 0–3 with byte 7 zero. A 24,592-byte fixture
gave offsets 16 and 16,400. A DOM stand-in exercised selection changes,
but native browser operation and playability remain untested. ROM Lab can
consume `inspectNESFile` and `nes-layout-v1`. Integration is unconfirmed.
A later proof could establish contiguous banks ending exactly at EOF.

## Earlier optimizer increment

2026-12-15 · [WABT wat2wasm](https://github.com/WebAssembly/wabt/blob/main/src/tools/wat2wasm.cc)
validates WAT by default, supports `-v` and names output with `-o FILE`.
[Binaryen wasm-opt](https://github.com/WebAssembly/binaryen/blob/main/src/tools/wasm-opt.cpp)
offers `-O3 -o FILE`, size-based `--converge` and execution via `--fuzz-exec`.
Neither validation nor size convergence proves equivalence. Kept JSON preview
and exclusive output creation with `Wide.recompile` as the only transform.

The original quickstart and 20 smoke invocations passed, including signed
and maximum-sized inputs, a second pass, malformed modules, collisions
and stack or magnitude refusals. The fixed profile caps input at 155 bytes,
stack depth at three and magnitude at 20000 with 81 source steps. Proofs
cover the restricted model and VM contract only. CLI glue and general Wasm
remain outside them. Independent depth-three and depth-four fixtures
remain useful for separating stack and magnitude diagnostics.
