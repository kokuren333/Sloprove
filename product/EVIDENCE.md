# Check signed stream alert proposals and replay bounded cooperative scheduling

2026-12-15 · [Launcher and accounting](os/APP.md) · [Runtime contract](os/os1.json)

Reviewed the preliminary scheduling comparison and local recompilation
research before editing. Independently checked both primary sources.

- [Zephyr cooperative time slicing](https://docs.zephyrproject.org/latest/kernel/services/scheduling/index.html)
  moves the caller of `k_yield()` behind eligible ready peers. Without
  one, execution can resume immediately. Separate yield counts from
  serviced requests and poll the oldest wait during long batches.
  Yield alone supplies no quantitative delay bound.
- [Linux 7.1 sched_ext](https://docs.kernel.org/7.1/scheduler/sched-ext.html)
  exposes `state`, `enable_seq` and per-scheduler events. A stalled
  runnable task or internal failure can abort the BPF scheduler and
  restore fair scheduling. Record activation separately from current
  state and clear the slot on veto. Linux addresses failure recovery
  where Zephyr describes voluntary handoff. Neither establishes
  exactly-once publication or a cost bound for this replay.

## Decision

Accept one bounded `os1` application and scheduler description against
separately pinned requirements. Reject arbitrary scheduler programs
and sampled output equality as admission criteria. A threshold of 8
also counts all six values 1 through 6, yet violates a pinned 7.
Compile the typed Mask through the VM encoding and compare the recovered
Mask to the pin. Use the existing Lean RV64 recompiler and execute both
blocks in its restricted model. Replay scheduling locally over the
checked results. The optional offer has no authority over the stream,
limits, veto or instructions.

## Observations

`python3 -B product/smoke.py` passed with Lean 4.36.0 and Python 3.14.4,
including the prior Wasm and rv1 checks. The six signed inputs gave
`111100` and four alerts. Wrong threshold, stale generation, unknown
operation, malformed bytes, excessive batches and the 33/34 byte
boundary exercised fallback. Invalid requirements failed closed.
Vetoes at all six positions each gave seven attempts, six ordered
commits, a cleared slot and original-pair recovery. At index 3 the
ledger charged ten block steps. The two monitor requests waited at
most two attempts. A request at index 2 with delay 1 admitted fixed
batches 1 and 3 but excluded 2 and 4.

A separate local check used the six Lean results with all 64 release
maps, delay 1 through 4 and each veto position or none. All 1,792
replays agreed with independently computed fixed batch endpoints and
per-request waits reconstructed from attempt indices. The evidence
title, relative links and whitespace checks passed.

| Workload | COOP units | Best fixed compact units | Difference |
| --- | ---: | ---: | ---: |
| Six samples, ready 110000, delay 2 | 38 | 30 | +8 |
| Same with veto at 3 | 47 | 39 | +8 |
| 64 samples, alternating eight ready and eight quiet, delay 1 | 402 | 417 | −15 |
| Same with delay 2 | 354 | 321 | +33 |

The long fixture uses i32 minimum, cut 63 and cap 8. At delay 1 the
extension used 36 dispatches versus 64. At delay 2 it used 20 versus
32. The equal-weight proxy charges three events per batch and 69 extra
events for the extension over 64 samples. With one unit per poll,
break-even needs 23 saved batches. A different weight can erase the
only win. These totals include modeled checks, service, lookup and
recovery. They do not establish a guest instruction or speed gain.

Ran the [launcher example](os/APP.md) with GNU time including temporary
builds. Single host observations were 12.82 s and 663292 KiB maximum
RSS with the synthetic offer, 12.29 s and 661472 KiB without it, and
12.27 s and 666032 KiB with veto 3. Exits were 0, 0 and 1. Invalid
veto 6 returned 2 and no plan. Both linked blocks would require 12
code bytes. Guest image size and RAM are unknown. No model, inference
cost or tokens measured. No boot, device integration, persistent
reuse or full verification gate here. The existing proof covers the
fresh RV64 block only. CLI, counting, scheduling, lifecycle and costs
remain empirical.

**Runtime handoff** — the supplied report for `5900ae2` recorded a
1,066 instruction loss to fixed compact. This checkout did not replay
that revision. Independently pin the [fixture](os/os1.json) and reject
its four bad offers before activation. Replay the six samples with
veto 3, then both 64-sample patterns against all eligible fixed
batches. Record committed indices, waits, retired instructions including
monitoring and retry, image bytes and peak RAM. Research should prove
a fresh-call stream fold with one commit per index and a charged
single-to-pair retry before extending block guarantees to recovery.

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
