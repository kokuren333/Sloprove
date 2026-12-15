# Check ROLL 8 alert proposals and compare direct and rolling RV64 counts

2026-12-15 · [Launcher](os/ROLL.md) · [Fixture and crossover](os/os1.json)

Reviewed the preliminary comparison, local recompilation research and
RV64 block contract before editing. Independently checked both sources.

- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  requires an exact inverse and restarts aggregation on a null result
  from `minvfunc`. Its float8 example loses 1 after subtracting 1e20.
  Keep contributions integral and reseed after lost continuity.
- [SQLite §5](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  shows `xInverse(4)` followed by `xStep(8)` changing 12 to 16.
  `xValue()` reads the result while preserving context. Separate the
  private update from observation and replacement of the saved count.

PostgreSQL specifies a recomputation path while SQLite illustrates
callback order. Neither supplies a veto protocol or an MCU cost model.
Reject preserving a count through disable. In the sample, reusing 4
from start 1 at start 3 would subtract 1 and add 1, yielding 4 where
the direct reference gives 3. Clear state even on same-tick reactivation.

## Results

`python3 -B product/smoke.py` passed all five groups on Python 3.14.4
and Lean 4.36.0 with warnings as errors for Lean. The app uses the
typed Mask round trip, actual `RV64.recompile` and both execution traces.
Lean checked the threshold and width and generated direct reference
counts. The staged trial published **4, 4, 3, 3, 2** with modes seed,
update, direct, seed, update. All five veto positions recovered. The
last veto left three stores, six attempts and five publications.
The maximum trial reached 58 attempts and 1,856 modeled block steps on
fixed original direct including the reference checks.

No offer used compact direct. Stale, malformed, wrong-width, excessive
width, oversized and wrong-threshold offers fell back. Cut 8 failed
even on an indistinguishable stream. Invalid starts, lifecycle, pins
and veto were refused. The tests independently recomputed counts and
charged attempts, loads, arithmetic, stores and block steps per row.

| Work | Selected | Compact direct | Compact rolling | Excess over best fixed |
| --- | ---: | ---: | ---: | ---: |
| Five dense, no offer | 306 | 306 | 244 | 62 |
| Five dense, always enabled | 249 | 306 | 244 | 5 |
| Disable at 2, enable at 3 | 286 | 306 | 244 | 42 |
| Same with veto at 4 | 352 | 373 | 310 | 42 |
| Nine, zero adjacent pairs | 572 | 550 | 568 | 22 |
| Nine, one adjacent pair | 555 | 550 | 550 | 5 |
| Nine, two adjacent pairs | 537 | 550 | 532 | 5 |

The last three trials hold the 24 samples and nine publications fixed.
One adjacent pair saves 18 units, exactly covering nine probes and
nine stores. With continuous activation each isolated start trades
a store for a lookahead at equal weight. Seeding also costs a lookahead.
**No adaptive advantage** under these [weights](os/ROLL.md#execution-and-costs).
The crossover concerns only the fixed alternatives.

GNU time observations for the documented launcher included temporary
imports, Lean checks, replay and output. No offer, synthetic offer,
final veto and width 7 gave exits 0, 0, 1, 1, elapsed 12.26, 11.88,
11.84, 11.62 s and peak RSS 667360, 655112, 662044, 670880 KiB.
Veto 5 exited 2 with no plan. One saved start and count, 12 block bytes,
up to 256 packed sample bytes and 57 start bytes are payload bounds.
No guest boot, RAM, image, speed, persistent reuse, inference, deployment
or full gate. Only the restricted fresh block has a cited local proof.

**Runtime handoff.** The supplied Runtime `5832ae77` and Research
`b2d14246` summaries informed the replay. Their changes are separate.
Replay `roll.crossover` with the same checks and compare retired
instructions, image bytes and peak RAM for all three strategies. Check
the staged fixture with a private final retry separately. Confirm the
request ordinal and start offset before considering interchange.
Research should connect gap invalidation and a fresh seed to the
single-publication result before extending coverage to this lifecycle.

## Earlier FAIR 2 replay

2026-12-15 · [Launcher](os/FAIR.md) · [Zephyr workqueues](https://docs.zephyrproject.org/latest/kernel/services/threads/workqueue.html#defining-and-controlling-a-workqueue)
separate draining and resubmission. [Linux 6.17 NAPI](https://docs.kernel.org/6.17/networking/napi.html#datapath-api)
distinguishes exact budget use from completion. Kept releases outside
the slot on a publication clock. Both FIFOs published `111100` with
one guard stop. All 12 veto positions recovered. At A:3 the private
retry stayed at tick 4. Staged cost was 91 versus 65 best fixed and
101 versus 81 with that veto. Continuous service cost 73 versus 65.
The largest trial used 129 attempts and 258 pair steps. Earlier host
examples took 11.69–11.85 s. Guest compatibility remains unconfirmed.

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
