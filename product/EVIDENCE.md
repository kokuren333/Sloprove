# Compile and replay signed max8 trees through AxiomVM and x86 64

2026-12-16 · Reviewed the supplied preliminary comparison, published lane
notes, [research](../spec/RecompileResearch.md) and [RV64 scope](../spec/RecompileRV64.md).
Independently checked both primary sources before editing.

- [LLVM Language Reference, llvm.smax](https://llvm.org/docs/LangRef.html#llvm-smax-intrinsic)
  defines `llvm.smax.i32(i32, i32)` by signed comparison. Its vector form
  works per element. Use seven explicit binary joins to reduce eight
  values and test an unsigned substitution on opposite signs.
- [GCC x86 options §3.20.55](https://gcc.gnu.org/onlinedocs/gcc/x86-Options.html)
  gives generic `-march=x86-64` SSE2 support and distinguishes instruction
  selection from `-mtune`. Reject `-march=native`, which enables local
  extensions. Freeze generic tuning for both C builds. LLVM specifies
  each result and GCC constrains the available instructions. Neither
  checks the emitted join sequence or predicts a speed advantage.

## Shared L0 result

[One-command replay and handoff](MAX8.md) · [Fixture and limits](max8.json).
`python3 -B product/max8.py --compare` returned **[8,8,5,9,8]** on starts
0, 1, 3, 11, 12 for all four variants. The untimed launch returned both
trees with identical bytes to their respective comparison rows.
Linux x86-64 SysV, Python 3.14.4, Lean 4.36.0, GNU objdump 2.46.
GCC 15.2.0 assembled both generated functions. Both fixed C builds
used the same eight-element loop at `-O3 -march=x86-64 -mtune=generic`.

| Variant | Tree depth | Function bytes | Derived instructions over 5 calls | Compile and link wall ms |
| --- | ---: | ---: | ---: | ---: |
| Reference | 7 | 59 | 115 | 13.994 |
| Balanced | 3 | 59 | 115 | 10.981 |
| GCC 15.2.0 | — | 121 | 165 | 30.580 |
| Clang 23.1.1 | — | 73 | 95 | 60.283 |

Balancing tied the reference on both size and instruction count.
Clang used 14 more bytes and 20 fewer instructions across five calls.
Counts derive from contiguous straight-line disassembly including return.
One wall sample includes emission or C source selection through linking.
Shared Lean build, checking and VM replay added **10.348 s** once.
These samples exclude native inspection and execution. No end-to-end
win, runtime latency, hardware count, RAM, p99 or break-even claim.

[Max8.both_exact](Max8Proof.lean) proves equivalence to the fixed left
fold for all integer windows via seven fresh [encoded VM](Max8VM.lean)
calls per tree, 30 bits per node, fuel six, stack three. The local
`#print axioms` check listed propext, Classical.choice and Quot.sound.
Python checks tree identity and values, disassembled operations, linked
and loaded bytes and native results. No proof covers extraction, CLI,
x86 lowering, tools, measurements or deployment. No existing constant
threshold rewrite applies to two variable inputs. Supervisor gate pending.

`python3 -B product/smoke.py` exited 0 with ten groups passing despite
three stream descriptor warnings. Tests covered 256 endpoint masks,
negative ties, unique winners in each slot, 8200 samples, 1025 starts,
17 invalid inputs with empty stdout, changed tree and Boolean substitutions.
An unsigned CMOV substitution matched its listing but failed native replay.
Six additional public `--stdin --compare` traces used sample i equal to
`(37*i % 257)-128`, length 8200, start zero and 1024 increments.
Fixed strides 1 and 8, then alternating blocks of 1, 8, 64 and 512
increments starting with stride 1 gave sums 113222, 113125, 113121,
112878, 113173 and 113187. All four variants matched sorted windows.
Each call uses only its current window. No adaptation or holdout here.

L1 should replay these exact traces, price lookup, eviction and fallback
against fixed recomputation and test duplicate winners leaving the frame.
The published runtime retry tests motivate checking each publication.
Request a research proof relating signed i32 compare and conditional move
to the two-input node with live register and readable memory conditions
before native adoption. No sibling integration, external program or game
benchmark, held-out input, program or target evaluation in this slice.

## Earlier compact AxiomLang rolling alert replay

2026-12-16 · Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md) and supplied lane evidence.
Independently checked both primary sources before editing.

- [Python 3.14.11 itertools recipes](https://docs.python.org/3.14/library/itertools.html#itertools-recipes)
  primes a bounded deque with n−1 items in `sliding_window` and emits
  after each append. Seven inputs give five full triples. Use that
  membership rule to check all five eight-sample windows on 12 inputs,
  even when the caller selects only three. The recipe specifies no retry.
- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  permits a null result from `minvfunc` to force a full recount of the
  current frame. Removing 10²⁰ from a floating sum can leave zero when
  one is required. Use exact integer contributions and retry on the
  original pair at the same start. PostgreSQL addresses state inversion
  while Python defines membership. Neither establishes safe publication
  or RV64 equivalence.

### One compact source through window publication

[Run the example](os/APP.md#create-and-replay-a-rolling-alert-app).
`predicate-roll` keeps the 18-byte p1 reader and [os1 plan](os/os1.json).
The caller pins signed i32 COUNT_LT 7, width eight, starts and lifecycle.
Rejected adding scheduling or recovery fields to model output. A pure
predicate cannot authorize a change to either. [Lean](os/Stream.lean)
now returns both regenerated source and full counts from one invocation.
It checks `AxiomLang.infer`, Mask and VM execution, then the fresh dead-a1
pair `930570003325b500` at fuel 2 and `RV64.recompile` result `13257500`
at fuel 1. The host rechecks the exact artifacts, traces and all counts
around preview. The preview shows signed `x < 7`, Bool, effects `[]`
and starts 0, 2, 4. Full counts were [2, 1, 0, 1, 2].

`python3 -B product/smoke.py` passed all nine groups with Python 3.14.4
and Lean 4.36.0. Three standalone launches matched the preview and
[ledger](os/ROLL.md#execution-and-costs). Fixed columns use compact
blocks. All six fixed trials face the same faults as the selected row.

| Trial | Exit | Counts | Attempts | Block steps | Units | Direct | Adjacent | Stride two |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Admitted | 0 | [2, 0, 2] | 3 | 64 | 171 | 184 | 190 | 166 |
| Veto 2 | 1 | [2, 0, 2] | 4 | 96 | 237 | 251 | 256 | 232 |
| Veto 2 and failed retry | 2 | [2, 0] | 4 | 96 | 236 | 250 | 255 | 231 |

**Fixed stride two won by five modeled units each time.** The difference
was one offer check, three lifecycle actions and one lookahead. The last
row charges two admissions, three lifecycle actions, three dispatches,
four lookups, one decision, three probes, two stores, 56 loads, 96 block
steps, 56 arithmetic operations, four checks, two recoveries, two commits
and two yields. The shorter prefix precludes a full-run gain comparison.

Both faults at start 4 changed 2 to 3 privately. Only the first two
windows survived, with a cleared slot and null plan. [Smoke](smoke.py)
swept ordinals 0–2 for single and double faults. Missing, stale, malformed,
oversized, unsupported and wrong-cut offers never activated the slot.
Cut 8 failed even when its count matched. Changing preview starts or an
unrequested count's type stopped replay. A clean rerun matched. At 64
alternating i32 extrema the final failed retry retained 56 counts of four
in 58 attempts. Fixed original direct reached 1,856 modeled block steps.

The two blocks total 12 bytes. Packed inputs need at most 256 sample
bytes and 57 starts. One reusable start and count last only within a
trial. Host construction, alternative search and diagnostics are outside
the model. No guest image, RAM, time, model, token or monetary measurements.
The block proof excludes CLI, policy, rolling arithmetic, effects isolation,
publication and recovery. Full verification is external.

Runtime should independently bind the linked blocks and caller policy,
replay this [fixture](os/os1.json) at fresh entries and check that a
failed second attempt leaves two publications and the last completed
scores unchanged. Compare against fixed stride two including recovery.
The supplied runtime report motivates this check. No sibling code,
persistent resume, guest transport or deployment is included.

## Earlier predicate retry at one sample

2026-12-16 · [SQLite testing](https://www.sqlite.org/testing.html)
and [Linux fault injection](https://docs.kernel.org/6.12/fault-injection/fault-injection.html)
informed the [per-sample prefix checks](os/APP.md#check-the-committed-prefix).
Six positions passed. Veto 3 and failed retry retained `111` with a null
plan after five attempts. Admitted, veto and terminal costs were 48, 54
and 40 versus 37, 46 and 32 fixed compact. At 64 samples and cut −64
the last failed retry retained 63 bits and 32 alerts in 65 attempts.

## Earlier exact artifact and review checks

2026-12-15 · [Python 3.14](https://docs.python.org/3.14/builtins/stdtypes.html#boolean-type-bool)
allows Boolean and integer equality. [python-jsonschema 4.25.0](https://python-jsonschema.readthedocs.io/en/v4.25.0/_modules/jsonschema/_types/)
excludes Booleans but its Draft 6 integer check accepts integral floats.
Use exact recursive [p1 checks](os/predicate.py). Three prior host
substitutions reached activation. Boolean compact fuel and a float trace
bit now give `inconsistent_reference`. Boolean preview fuel and integer
eligibility give `inconsistent_review`. All four exited 2 before scheduling
and fresh Lean replays matched the clean run. All eight groups passed.

## Earlier open writer and recovery

2026-12-15 · [Python poll.poll](https://docs.python.org/3.14/library/select.html#select.poll.poll)
uses milliseconds. [Linux poll(2)](https://man7.org/linux/man-pages/man2/poll.2.html)
allows queued bytes on hangup. [pipe(7)](https://man7.org/linux/man-pages/man7/pipe.7.html)
distinguishes EAGAIN from EOF. Keep one 1000 ms deadline for 18 bytes
through EOF, probe byte 19 and restore blocking mode. This bounds intake
waits only. An open writer previously blocked at 1.5 s. The updated
probe timed out at 1.0051 s. Two fragments passed at 300 ms. A trailing
byte, slow fragments and EOF at expiry failed. Timeout gave exit 1,
zero activations and checked FIXED batch 1 at 38 modeled units excluding
host wait. Missing Lean gave exit 2 with no preview or plan.

## Earlier compact AxiomLang alert replay

2026-12-15 · [CEL](https://cel.dev/overview/cel-overview) separates
environment checking from evaluation. [Wasmtime deserialization](https://docs.wasmtime.dev/api/wasmtime/struct.Module.html#method.deserialize)
requires trusted artifact provenance. Pin Int slot zero, Bool result
and empty effects, regenerate both blocks locally and check them before
and after preview. The 15-byte `p1:00000001:x<7` uses `AxiomLang.infer`,
a recovered Mask, 39 VM bits, stack 3 and fuel 6. The pair
`930570003325b500` at fuel 2 became `13257500` at fuel 1. Veto 3 took
seven attempts, six commits and ten block instructions. A cutoff of 8
matched a stream missing 7 but failed intent at witness 7. Stale,
malformed, oversized, block, trace, fuel and preview changes failed.
Cut −64 reached 96 VM bits, 64 samples and 65 attempts. Canonical
research framing vectors remain pending.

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
