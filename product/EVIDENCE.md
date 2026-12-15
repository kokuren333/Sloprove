# Check the previous Crossing route and report the first blocked move

2026-12-15 · [Retro Harness guide](retro/README.md). Reviewed the preliminary
comparison, local CLI and marketing handoff, then checked both primary
sources before editing.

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

## Decision and local results

`compare BEFORE AFTER` reuses the original breadth-first directions and
the same four offsets. Both boards have fixed dimensions, so with unchanged
endpoints only a new wall can break the route. A moved start or goal skips
replay with `valid: null` and reason `endpoints_changed`. Rejected using
distance or direction equality as a proxy. The paired check addresses the
author's edit directly. Pixel and audio comparisons belong to ROM Lab.

- `python3 -B product/retro/smoke.py` exited 0 on Python 3.14.4.
  `RR` hit cell 1 on move 1 and the new solution was `DRRU`. In reverse,
  all four old steps succeeded. Blocking 1 and 8 gave `no_route`, exit 1.
  The two-wall case hit 61 before 53. Tests also covered moved endpoints,
  all nine format pairs, 48 invalid files and unchanged inputs.
- Ran the guide with temporary filenames. Opening cell 3 preserved the
  old solution. Closing it blocked move 3 at row 0, column 3 after two
  steps. Both directions gave 14 → 14 moves and exit 0. The reverse
  report matched the documented JSON excerpt.
- Separately enumerated all wall masks and distinct ordered floor endpoints
  in a 3×3 corner with the rest blocked. Of 9,216 boards, 6,792 connected.
  For all 692,040 ordered connected pairs sharing endpoints, an independent
  flat-index walk checked the generated route and located its first missing
  floor cell on the second board. All in-process replay reports agreed,
  with 579,136 successes and 112,904 blocks across all four directions.
- `python3 -B product/smoke.py` passed on Lean 4.36.0 (38 → 36 bytes,
  result 8192 and refusals). `node product/nes/smoke.js` passed on
  Node v26.13.1 (16 accepted and 63 refused).

Only one generated Crossing v1 solution of at most 63 moves is checked.
No supplied code ran and no packs were mounted. No engine behavior,
timing or CLI correctness follows from Lean. Full verification and
commit remain external.

**Research request** — for a valid route of at most 63 orthogonal moves
on an 8×8 board and an edited board with the same endpoints, prove that
successful replay visits only adjacent floor cells and ends at the goal.
For a block at move k, show that the first k − 1 steps succeed and target
k is a wall. Leave file formats and optimality outside the statement.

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
