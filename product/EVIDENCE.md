# Check offline RV64 threshold proposals against the Lean recompiler

2026-12-15 · [CLI and trust boundary](os/README.md) · [Runtime fixture](os/contract.json)

Reviewed the preliminary handoff, recompilation research and RV64 contract.
Independently checked the following primary sources before implementation.

- [RISC-V ISA 20260120 §1.1.4](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
  specifies ADDI with a sign-extended 12-bit immediate and signed 0/1
  comparisons for SLT and SLTI. SLTIU uses unsigned operands. This fixes
  the operation but says nothing about the next use of a1.
- [Verified Peephole Optimizations for CompCert §§4.1–4.2](https://sandcat.cs.washington.edu/web/papers/peek-mullen-pldi16.pdf#page=5)
  computes live registers by iterating a dataflow analysis to a fixed
  point and checks that rewrites preserve live outputs. That x86 analysis
  does not supply RV64 caller facts. Bind the caller's scratch declaration
  to the task and preserve both writes when live.
- [riscv-opcodes rv_i, lines 19–21 and 28](https://raw.githubusercontent.com/riscv/riscv-opcodes/master/extensions/rv_i)
  assigns funct3 2 and 3 to SLTI and SLTIU under the same opcode.
  Construct test words from fields independently of Lean and reject
  `13357500` even though its size and fuel agree.

## Decision and observations

The entire 36-byte task is the proposal key. Read at most 57 bytes to
screen one 56-byte offer. Require exact agreement with
`Recompile.RV64.recompile` on both bytes and assigned fuel. Reject
sampled a0 equality because it misses the observable a1 write. A refusal
keeps the independently computed reference if the task was admitted.
A veto emits only the original pair before any execution.

- `python3 -B product/smoke.py` passed on Lean 4.36.0 and Python 3.14.4.
  All 20 existing Wasm invocations and 38 RV64 cases passed. The latter
  include absent and exact offers, stale generation, source, liveness and
  budget, wrong threshold, unsigned comparison, malformed and unknown
  data, wrong fuel, the 56/57-byte boundary, live scratch, low fuel and
  rollback. Each invocation emitted one report. Invalid tasks had no plan.
- Ran both [launcher examples](os/README.md). Without a model and with
  the exact synthetic offer, `930570003325b500` at fuel 2 became
  `13257500` at fuel 1. One host observation each with GNU time including
  temporary builds gave 11.89 s and 659184 KiB maximum RSS without an offer,
  11.87 s and 673728 KiB with one. These are single launcher observations,
  with no guest RAM or comparative timing conclusion.
- Ran `lean -DwarningAsError=true --run tests/RecompileRV64.lean` with
  existing local imports. All 128 rows completed. At 7 both CLI plans
  matched the emitted blocks for their scratch policies. The five results
  were 1, 1, 0, 0, 0 for signed i32 minimum, 6, 7, 8 and maximum.

Only the dead-scratch block saves four code bytes and one modeled step.
The CLI and veto are outside the existing block proof. No model ran,
so model cost and tokens are unknown. No boot, runtime integration,
post-execution recovery, reuse or net performance test. Full verification
and commit remain external.

**Runtime handoff** — independently recheck the fixture at a fresh
boundary against the owned source and liveness. Compare baseline, accepted
single and forced rollback with one visible result per call. Measure
dispatch, check, retry and reuse instructions separately, plus image bytes
and peak guest RAM. Retaining both blocks alone costs 12 bytes.
For a late veto reserve three block steps before trying the single.
The Hosted retry proof concerns other jobs. Research should prove an
RV64 staged result with one publication and the full retry charge before
relying on that property.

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
