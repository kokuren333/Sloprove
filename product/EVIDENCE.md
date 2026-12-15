# Learn per job RV64 rolling policies across changing FAIR 2 workloads

2026-12-15 · [Offline session](os/FAIR_ROLL.md#learn-across-two-phases) ·
[Machine-readable fixture and bounds](os/os1.json)

Reviewed the preliminary comparison, local recompilation research, RV64
contract and supplied sibling evidence. Checked both primary sources
independently before editing.

- [PostgreSQL 18 PREPARE, Notes](https://www.postgresql.org/docs/18/sql-prepare.html)
  describes session-scoped plans. In auto mode it averages estimated
  custom costs for five executions and compares a generic plan, allowing
  for replanning expense. Keep a session-local preference and charge
  reconsideration. Reject five warmup runs because the first four already
  exhaust one phase. Use only the last completed invocation per job.
- [SQLite statement status parameters](https://www.sqlite.org/c3ref/c_stmtstatus_counter.html)
  count a RUN on the first step of a reset cycle. VM_STEP is a work
  proxy with undefined results above 2,147,483,647. MEMUSED estimates
  heap bytes and ignores reset. PostgreSQL informs selection. SQLite
  informs reporting. Separate invocation counts, cumulative work and
  retained state. Neither source predicts RV64 retirement or MCU RAM.

## Results under changing work

`python3 -B product/smoke.py` passed all seven groups with Python 3.14.4
and Lean 4.36.0. The unchanged [Lean entry](os/Stream.lean) compiled and
recovered the typed Mask, ran `Recompile.RV64.recompile` at fuel 2 with
dead a1 and executed both forms. Each attempt, discarded work included,
had to equal the direct Lean count. The CLI showed the signed predicate,
width, empty effects and both artifacts before replay. Each invocation
rechecked the two blocks and reset both windows.

The synthetic offer ran four invocations with gaps of three for A and
one for B, then four with starts exchanged. Both jobs began at stride2.
Invocation two used direct A and adjacent B. Invocation five still used
those choices. Six through eight used adjacent A and direct B. All 144
published counts were four. Below, each fixed minimum holds one of 72
configurations constant over that entire prefix.

| Invocations | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Learned | 1032 | 2045 | 3058 | 4071 | 5228 | 6241 | 7254 | 8267 |
| Best fixed | 971 | 1942 | 2913 | 3884 | 4950 | 5940 | 6930 | 7920 |
| Excess | 61 | 103 | 145 | 187 | 278 | 301 | 324 | 347 |

**Every prefix lost to fixed service.** Against the 8,768-unit no-offer
direct default, learning saved 501. Against compact cap 2 with both jobs
adjacent, fewer probes, stores and clears saved 133. Missing eight
adjacent hits after the exchange cost 144. Learning added 224 and
offer, lifecycle and grant decisions added 112. The net loss was 347.
These are [modeled units](os/FAIR_ROLL.md#costs-and-bounds).

A fresh run vetoed A:8 in invocation eight at tick 15. One private
eight-call original retry gave 145 attempts and the same 144 publications.
Cost rose to 8,339 versus 7,992 fixed. Vetoing the first invocation
after exchange in a shorter run preserved both previous preferences.
A varied stream required a fresh seed at start 3 after A ended at 2.
The new checks reconstructed all 72 cumulative rows from single runs.
A corrupt retry and swapped artifact failed separately. Absent, malformed,
oversized, stale, wrong threshold and overbudget offers kept direct service.
Phase length 5 exited 2 with no plan. The maximum case reached 912
publications, 913 attempts and 29,216 modeled block steps.

GNU time observed the launcher including imports, reference, comparisons
and JSON once per case. Direct, learned and veto exited 0, 0, 1 in
12.17, 12.33, 12.09 seconds with peak host RSS of 658348, 656628,
653708 KiB. The 12 block bytes, four bits for two possible preference
fields, six bytes of observation scratch and four bytes of window state
are payload figures. Only the blocks were emitted. Python retains bounded
diagnostic records. No guest image, RAM, timing, model or token trial.
Only the restricted fresh block carries the local proof. Intent, CLI,
learning, scheduling, costs and recovery remain empirical. No full gate,
deployment or persistent storage.

**Handoff.** The supplied Runtime `1a7932be` and Research `bac973b7`
reports are separate evidence. Runtime should replay `fair_roll.session`
against compact cap 2 with both jobs adjacent, measuring instructions,
image and peak RAM including the fifth invocation and final A:8 recovery.
Research should check whether its lifecycle result covers discarding
both pending preferences on veto while clearing both windows and
preserving each FIFO projection.

## Earlier mixed stride FAIR 2 replay

2026-12-15 · [Kafka Streams](https://kafka.apache.org/documentation/streams/architecture/)
motivated independent state and [SQLite window callbacks](https://www.sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
informed private subtraction and addition. The staged sample gave A
2, 0, 2 and B 2, 1, 1 at 382 versus 329 fixed. All six vetoes recovered.
A:2 retried at tick 5 at 448 versus 413. Continuous service cost 339,
direct 369. Uneven work cost 595 versus 569 fixed, with direct A and
stride2 B saving 13 over uniform. The maximum trial reached 114
publications, 115 attempts and 3,680 block steps. Earlier launches took
12.22–12.58 seconds. Same-tick resets cleared both caches.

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
