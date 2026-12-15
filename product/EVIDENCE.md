# Extend ROLL 8 to stride two and check private retry against fixed RV64 policies

2026-12-15 · [Offline launcher](os/ROLL.md) · [Fixtures and limits](os/os1.json)

Reviewed the preliminary comparison, local research notes and RV64
contract. Independently checked the two implementations before editing.

- [pandas 2.2.3 `roll_sum`](https://raw.githubusercontent.com/pandas-dev/pandas/v2.2.3/pandas/_libs/window/aggregations.pyx)
  lines 141–159 rebuild for nonmonotone bounds or disjoint windows.
  For monotone overlap the removal and addition loops cover both
  changed ranges. Use those ranges on exact RV64 predicate bits.
  Its compensated floating point sums and NaN handling do not apply.
- [PostgreSQL window executor](https://doxygen.postgresql.org/nodeWindowAgg_8c_source.html#l00815)
  lines 815–852 restart on exclusion or no overlap. A false return
  from `advance_windowaggregate_base` requires the caller to restart
  that aggregate. This adds a recovery rule beyond the range update.
  Discard the cache on veto and recount the same pinned window privately.
  An inconsistent reference still stops the run. Neither source establishes
  single publication or MCU cost.

Keep `os1:GEN:COUNT_LT:7:ROLL:8` unchanged. Only operator-pinned starts
select the stride. Cap reuse at two and keep one volatile start and count.
Reject unrestricted overlap. At stride four the update already needs
eight calls before cache overhead. Stride three remains a full recount.
Every lifecycle action clears the saved pair, including same-tick changes.

## Offline results

`python3 -B product/smoke.py` passed all five groups with Python 3.14.4
and Lean 4.36.0. The launcher ran the typed Mask round trip and actual
`Recompile.RV64.recompile` at fuel 2 with dead a1. Lean executed both
blocks and summed the original bits at every full start. The smoke test
also counted directly from signed input and audited charges per trial.

The [sample](os/ROLL.md) published **2, 0, 2** at starts 0, 2, 4.
The seed and two updates used 8, 4, 4 calls before checking. All three
veto positions recovered. Veto ordinal 2 retried start 4 on the original
pair with four attempts, three publications, two stores and 96 modeled
block steps including checks. Corrupting the second arrival separately
in the compact update and the original retry caused `inconsistent_replay`
in each test. Stale and stride-suffixed offers fell back to compact direct.
Same-tick disable/enable and revert/add/enable both forced a fresh seed.

| Work | Selected | Compact direct | Adjacent only | Strides 1 and 2 | Excess over best fixed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sample without offer | 184 | 184 | 190 | 166 | 18 |
| Sample enabled | 171 | 184 | 190 | 166 | 5 |
| Enabled with veto 2 | 237 | 251 | 256 | 232 | 5 |
| Six windows, zero reusable steps | 383 | 367 | 379 | 379 | 16 |
| Six windows, one stride of two | 372 | 367 | 379 | 367 | 5 |
| Six windows, two strides of two | 360 | 367 | 379 | 355 | 5 |

The last three rows use `roll.crossover.samples` and
`roll.crossover.stride_two`. One stride-two update saves four compact
evaluations worth 12 units, covering six probes and six stores. The
enabled sample beats compact direct by 13 but loses five to fixed
stride two, including one offer check, three actions and one lookahead.
**No net adaptive advantage** in these trials. All six fixed rows
include the same direct original checks, dispatch and veto rules.
The [weights](os/ROLL.md#execution-and-costs) model operations.

GNU time on the launcher including imports, checking, replay and output
gave exits 0, 0, 1 for no offer, synthetic offer and final veto. Single
observations were 12.25, 12.58, 12.57 seconds and 670008, 671696, 661608
KiB peak host RSS. The two RV64 blocks total 12 bytes. The packed input
bounds remain 256 sample bytes and 57 start bytes. At most 58 attempts
and 1,856 modeled block steps per trial. Only the fresh block has a
cited local proof. No proof of intent, replay, recovery or cost. No guest
boot, image or RAM measurement, persistent reuse, model run, full gate
or deployment.

**Runtime handoff.** The supplied Runtime `e3be89e4` and Research
`20f728e9` reports describe separate work. Replay `roll.stride_two`
with veto ordinal 2 and compare retired instructions, image bytes and
peak RAM across the three six-window profiles, including the cost of
testing both strides. Check the fixed tie before selecting a guest
policy. Research should relate the one-pair invariant to same-tick
reactivation and a private original retry across mixed strides 1, 2
and larger gaps.

## Earlier adjacent windows

2026-12-15 · [PostgreSQL 18 moving aggregates](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
requires exact removal or restart. [SQLite window callbacks](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
separate observation from mutation. The staged fixture still publishes
4, 4, 3, 3, 2 at 286 versus 244 fixed and 352 versus 310 with veto 4.
All five veto positions recovered. Nine windows with zero, one and two
adjacent steps cost fixed rolling 568, 550 and 532 against direct 550.
The earlier adjacent-only selection cost 572, 555 and 537. The same
starts now cost 477, 484 and 478 using stride two. The old miss and tie
controls still run with the larger gaps widened to three or more.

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
