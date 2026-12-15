# Check compact AxiomLang alert proposals before offline RV64 replay

2026-12-15 · [Application CLI](os/APP.md) · [Predicate fixture and limits](os/os1.json)

Read the preliminary review, local recompilation research, Mask and RV64
contracts and supplied lane evidence. Independently checked both primary
sources before editing.

- [CEL, phases of expression processing](https://cel.dev/overview/cel-overview)
  separates a caller-declared environment from source. Checking resolves
  variables and functions before repeated evaluation of the AST. Pin
  Int slot zero and require Bool before constructing the count mask.
  Type checking alone cannot distinguish two well-typed cutoffs.
- [Wasmtime 53.0.0-dev, Module::deserialize](https://docs.wasmtime.dev/api/wasmtime/struct.Module.html#method.deserialize)
  performs limited checks and requires the caller to establish unchanged
  output of serialize or precompile_module. It rejects other versions.
  CEL guides source admission. Wasmtime highlights the separate problem
  of binding the executable. Reject supplied bytes and saved plans as
  input. Regenerate both blocks locally and recheck their exact bytes
  and fuel against the pin after preview. Neither source proves this
  host binding or predicts MCU costs.

## One signed stream

The local `p1:00000001:x<7` fixture is 15 ASCII bytes before LF.
The reader stops by byte 19 and permits one flat record of at most
18 bytes. Its version pins the operation, types and empty effects.
[Stream.lean](os/Stream.lean) applies `AxiomLang.infer [.int]` to
Raw, requires Bool and checks erasure. The inferred predicate feeds
the integer mask. Compile, encode, recover and compare to the independent
Mask before replay. Re-encoding the recovered candidate also checks the
source on mismatches. Only the selected mask runs. Preview includes
the intent, decoded expression, effects, policy and artifacts before
any slot is staged. [Existing os1 plans](os/os1.json) stay separate.

`python3 -B product/smoke.py` passed all eight groups with Python 3.14.4
and Lean 4.36.0. For −8, −1, 0, 6, 7, 8 the 39-bit VM program at
stack 3 and fuel 6 agreed with both RV64 traces. With dead a1 at
fresh entry, `Recompile.RV64.recompile` took little-endian
`930570003325b500` at fuel 2 to `13257500` at fuel 1. Six commits
gave `111100` and four alerts. A veto at index 3 discarded a tentative
one. The pair retried index 3 and completed the stream. Seven attempts
cost ten modeled block instructions. The slot was empty at exit.

One-byte reads covered fragmented records. Stale generation, unsupported
cut, malformed or oversized input and wrong intent left the fixed
default intact. Cut 8 agreed on every sample of −8, −1, 0, 6, 8, 9.
The review still refused it and exposed x = 7 as a counterexample.
Block, fuel, source, trace and preview-effect changes failed checks.
Cut −64 reached 96 VM bits, 64 samples and 65 attempts with a final veto.
The existing planner controls also passed for live a1 and low fuel.

GNU time observed the [launcher example](os/APP.md) and variants once
each, including local imports, checking, comparisons and output.

| Case | Exit | Trial units | Best fixed units | Host seconds | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| No offer | 0 | 37 | 37 | 12.70 | 665296 |
| Exact | 0 | 48 | 37 | 12.69 | 668996 |
| Veto 3 | 1 | 54 | 46 | 12.56 | 646260 |
| Cut 8 | 1 | 38 | 37 | 12.65 | 656752 |

An invalid veto at 6 exited 2 without a preview or plan. **Fixed compact
won against the proposal.** One extra admission, four lifecycle events
and six polls cost eleven [modeled units](os/APP.md#reading-costs).
Both trials charge dispatch, lookup, checks, commits and yields. Five
later compact dispatches reused the checked result on the clean run.
The 12 block bytes exclude image and RAM overhead. No guest or timing
advantage established. This was synthetic input with no model, token,
retry-cost or monetary measurement.

## Limits and handoff

Existing proofs address inference fidelity, budgeted VM execution and
the restricted RV64 block under its caller assumptions. Framing, source
binding, intent accuracy, CLI, lifecycle, costs and isolation remain
outside those claims. No new proof, full gate, persistent state, guest
boot or deployment. Generation freshness belongs to the caller.

The supplied Research `c0412373` excerpt names framing lemmas without a
complete wire grammar. That module is absent here. Research should
provide canonical accepted and refused byte vectors for checking
compatibility before any format adoption. Runtime should independently
pin the six-sample fixture, compare both linked blocks and policy before
activation and count publications across veto 3 against fixed compact.
Measure image, peak RAM and instructions including retry on guest.

## Earlier changing FAIR 2 work

2026-12-15 · [PostgreSQL 18 PREPARE](https://www.postgresql.org/docs/18/sql-prepare.html)
charges replanning across executions. [SQLite statement counters](https://www.sqlite.org/c3ref/c_stmtstatus_counter.html)
separate runs, work and memory. The [session](os/FAIR_ROLL.md#learn-across-two-phases)
kept one preference per job, clearing windows each invocation. All seven
prior groups passed. Two four-invocation phases published 144 counts.
Learning beat the 8,768-unit direct default at 8,267 but lost every prefix
to fixed service, ending 347 above 7,920. Final A:8 veto cost 8,339 versus
7,992. The maximum reached 912 publications, 913 attempts and 29,216
block steps. Guest measurements and lifecycle proof remain open.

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
