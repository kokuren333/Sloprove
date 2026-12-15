# Replay mixed stride RV64 rolling counts across two fair queues

2026-12-15 · [Offline launcher](os/FAIR_ROLL.md) · [Pinned fixtures](os/os1.json)

Reviewed the preliminary comparison, local recompilation research and
RV64 contract. Independently checked both primary sources before editing.

- [Kafka Streams architecture, Local State Stores and Fault Tolerance](https://kafka.apache.org/documentation/streams/architecture/)
  assigns each local store instance a dedicated changelog partition
  and restores the corresponding state before processing resumes.
  Keep one saved start and count per job. Reject a shared last window.
  In the continuous trial B starts at 0 between A's starts 2 and 4.
  Using B's start would turn A's stride-two hit into a miss. A volatile
  veto clears both stores because the whole extension is being reverted.
  No replicated log or recovery across restarts is available here.
- [SQLite window functions §5](https://www.sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  shows `sumint` removing 4 with `xInverse`, adding 8 with `xStep` and
  returning 16 with `xValue` before final cleanup by `xFinal`. Kafka
  informs state ownership. SQLite informs how to update and observe
  that state. Subtract and add the changed RV64 bits in a private
  value, then check it before changing either job's saved pair.
  Neither source establishes correctness of this replay or its costs.

## Offline results

`python3 -B product/smoke.py` passed six groups with Python 3.14.4
and Lean 4.36.0. [Stream.lean](os/Stream.lean) round-tripped the Mask,
ran `Recompile.RV64.recompile` at fuel 2 with dead a1 and executed both
blocks. Every tentative window, including a vetoed attempt and its
replacement, had to match the Lean sum of original bits. Smoke also
counted from signed input and reconstructed waits and cache charges
for selected and winning fixed traces.

The sample published A **2, 0, 2** and B **2, 1, 1**. The staged order
was A B B A B A. Veto A:2 discarded a four-call update at tick 5 and
retried start 4 privately with eight original calls. Seven attempts,
six publications, two stores and 172 modeled block steps including
checks. All six veto positions recovered. The longest ready wait was
two peer publications. With both caches live, a veto or same-tick
deactivation and reactivation cleared both. Separately corrupting
sample 11 in the compact update and original retry stopped each run
with `inconsistent_replay`. Stale, malformed, oversized, wrong threshold,
wrong width and overbudget offers fell back. The maximum trial reached
114 publications, 115 attempts and 3,680 modeled block steps.

| Work | Selected | Both direct | Both adjacent | Both stride2 | Best fixed | Excess |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Sample without offer | 369 | 369 | 365 | 329 | 329 | 40 |
| Enabled throughout | 339 | 369 | 365 | 329 | 329 | 10 |
| Disable at 1, enable at 3 | 382 | 369 | 365 | 329 | 329 | 53 |
| Same with A:2 veto | 448 | 444 | 437 | 413 | 413 | 35 |
| Uneven releases and gaps | 595 | 608 | 594 | 582 | 569 | 26 |

Each fixed column minimizes [modeled units](os/FAIR_ROLL.md#costs-and-bounds)
over both blocks and caps 1–4. Best fixed allows separate policies per
job, 72 choices overall. With `fair_roll.uneven`, A advances by three
and B by one or two. Compact cap 2, direct A and stride2 B saved 13
over the best uniform choice by avoiding six probes, six stores and
one clear. Continuous service on the sample saved 30 against direct
but lost ten to fixed stride2 from one offer check, three actions,
four grant decisions and two lookaheads. **No adaptive advantage.**

GNU time observed the launcher including imports, checks, comparisons
and JSON. No offer, staged synthetic offer and A:2 veto exited 0, 0, 1
in 12.58, 12.38, 12.22 seconds with peak host RSS of 646792, 666148,
653200 KiB respectively. Invalid B:3 exited 2 with no plan. These
single host observations do not predict guest costs. The RV64 blocks
occupy 12 bytes. Packed samples, starts and two saved pairs need at
most 256, 114 and 4 bytes respectively. Only the fresh block has the
referenced local proof. No proof of intent, CLI, scheduling, reuse,
recovery or cost. No model evaluation, guest boot, image or RAM
measurement, persistent state, full gate or deployment.

**Runtime handoff.** The supplied Runtime `fa6adb45` and Research
`92efd934` reports are separate evidence. Replay `fair_roll.uneven`
against direct A and stride2 B at cap 2. Measure retired instructions,
image and peak RAM including dispatch, checking and clearing both
caches. Repeat the staged fixture with A:2, recording publication
tick 5 and the single original retry. Research should check whether
the reported queue result covers a same-tick reset with two live
caches and a veto before either cursor advances.

## Earlier stride two replay

2026-12-15 · [pandas 2.2.3 roll_sum](https://raw.githubusercontent.com/pandas-dev/pandas/v2.2.3/pandas/_libs/window/aggregations.pyx)
updates both changed ranges. [PostgreSQL window executor](https://doxygen.postgresql.org/nodeWindowAgg_8c_source.html#l00815)
restarts on failed inverse. [Single ROLL 8](os/ROLL.md) at starts
0, 2, 4 returned 2, 0, 2 with 8, 4, 4 calls. All three vetoes recovered.
Enabled cost 171 against 166 fixed, or 237 against 232 with veto 2.
Six windows with zero, one and two stride-two edges cost fixed stride2
379, 367 and 355 versus direct 367. Selected cost 383, 372 and 360.
The earlier host examples took 12.25–12.58 seconds. Trial bounds were
58 attempts and 1,856 modeled block steps. Guest crossover remains open.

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
