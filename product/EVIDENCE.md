# Replay saved Crossing solutions and report the first failed move

2026-12-15 · [Retro Harness guide](retro/README.md#check-a-saved-solution).
Reviewed the preliminary comparison and supplied marketing summary, reproduced
the tied-route case locally and checked both primary sources before editing.

- [JSoko level menu](https://jsokoapplet.sourceforge.io/help/level-menu.html)
  exports every solution at the starting position but only the current
  history after play begins. A history may stop short. Take an explicit
  solution from the start and report `unfinished` for a legal prefix.
  Crossing has no box pushes, clipboard format or compressed move syntax.
- [NetworkX 3.7 all_shortest_paths](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.shortest_paths.generic.all_shortest_paths.html)
  generates shortest simple paths, using unit edge costs with `weight=None`.
  That would include both two-step solutions on the open fixture but
  exclude a winning detour that revisits the start. Reject enumeration
  and check the exact letters in order, allowing revisits before victory.

## Decision and local results

`replay BOARD MOVES` reads one validated Crossing v1 board and checks
1–256 uppercase `LRUD` steps. Exit 0 requires first arrival on the last
letter. Exit 1 covers refused inputs and failed solutions. A failed walk
reports its completed steps, last position and first illegal move if any.
`compare` shares the walker and retains its original report and exit codes.

- `python3 -B product/retro/smoke.py` passed on Python 3.14.4. With start
  0 and goal 9, adding wall 8 preserved `RD` and `previous_route.valid`.
  In JSON, PCK and GBA, saved `DR` won before the edit and failed on
  move 1 at cell 8 afterwards. A 256-step solution passed. The CLI
  refused 257 steps, empty or malformed strings, all four edge crossings,
  a wall on move 255, moves after victory, an unfinished walk and all
  48 invalid board fixtures. Inputs stayed unchanged.
- Ran the guide with temporary filenames. The 16-step detour won at 63.
  The edited game's 14-step solution failed on the original pack at
  move 3, wall 3, final position 2. The unchanged GBA round trip was exact.
- Independently checked all 1–5 letter strings in memory using flat
  offsets and row boundaries. For each start index, set goal to start
  XOR 9 and test open ground and a wall at start XOR 8. All 174,592
  reports agreed, including 1,376 wins, 72,676 unfinished walks, 52,064
  edge hits, 27,612 wall hits and 20,864 extra moves after victory.
- `python3 -B product/smoke.py` passed on Lean 4.36.0 (38 → 36 bytes,
  result 8192 and refusals). `node product/nes/smoke.js` passed on
  Node v26.13.1 (16 accepted and 63 refused).

These checks cover logical steps on connected 8×8 boards. No pack was
mounted or supplied program executed. No engine, button timing, hardware
or Lean verification of replay or CLI behavior. Full verification and
commit remain external.

**Research request** — for a validated 8×8 board and 1–256 orthogonal
steps, prove that a failed move k follows exactly k − 1 legal moves
and is the first attempt after victory, outside the grid or into a wall.
Prove that success first reaches the goal on the last step. Leave file
decoding and optimality outside the statement.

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
