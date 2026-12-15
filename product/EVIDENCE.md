# Inspect shortest Crossing routes in GBA images Godot packs and JSON

2026-12-15 · [Retro Harness guide](retro/README.md). Reviewed the preliminary
comparison and checked both primary sources before editing.

- [Godot 4.3 AStarGrid2D](https://docs.godotengine.org/en/4.3/classes/class_astargrid2d.html)
  uses A* with `diagonal_mode` defaulting to 0 (always allowed).
  `DIAGONAL_MODE_NEVER` restricts moves to four directions. With
  `allow_partial_path=true`, `get_id_path` can end short of the target.
  For a future host, mark walls solid, disable diagonals, keep partial
  paths off and require the last cell to equal the goal.
- [NetworkX 3.7 shortest_path_length](https://networkx.org/documentation/stable/_modules/networkx/algorithms/shortest_paths/generic.html)
  uses `bidirectional_shortest_path` for an unweighted source and target,
  returning `len(p) - 1`. The [API](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.shortest_paths.generic.shortest_path_length.html)
  raises `NetworkXNoPath` for disconnected endpoints. Count edges and retain
  `no_route`. The graph API leaves grid boundaries and wall rules to callers.

## Decision and local results

The prior sample edit opened a wall without saving a move. Prioritized
that first-use ambiguity. The marketing replay suggestion concerns the
separate GB/GBC runtime. No existing Crossing route report surfaced in
the local product tree or targeted public search. Unindexed work is unknown.

Replaced the connectivity walk with one shared breadth-first search
algorithm for validation and inspection. Each search queues at most 64
cells, trying left, right, up and down in order. Unit costs make the
first route to the goal shortest. Rejected a Godot runtime dependency
for this fixed grid. The filename suffix selects the existing bounded
decoder. Reports omit filenames and envelope sizes so authors can compare
the same board across formats.

- `python3 -B product/retro/smoke.py` exited 0 on Python 3.14.4.
  JSON, PCK and GBA reports agreed. Independent replay reached the goal.
  Opening `0x305` changed the chosen route at 14 moves. Opening cell 1
  on the 0-to-2 fixture reduced `DRRU` to `RR`. Blocking cells 1 and 8
  gave exit 1 and `no_route` in all three formats. Inspection preserved
  the input and directory entries. The 48 malformed conversion fixtures
  also produced matching inspection refusals.
- Replayed the guide in temporary storage. An extra destination argument
  exited 2 without creating a file. A separate in-memory Floyd–Warshall
  comparison covered every wall pattern in a 3×3 corner with all other
  cells blocked and all ordered distinct floor endpoints. All 6,792 routes
  replayed at the expected length and 2,424 pairs gave `no_route`.
  This sweep is outside smoke and covers only that subgrid.
- `python3 -B product/smoke.py` exited 0 with Lean 4.36.0. The optimizer
  folded 38 to 36 bytes with result 8192 and passed refusal checks.
  Some shell invocations printed stream warnings without failing.

No input was executed or mounted. No engine, emulator or hardware was
tested. Neither source establishes game equivalence. No Lean proof covers
the CLI, search or playback. Full verification and commit remain external.

**Research request** — prove soundness of a replay checker for up to 63
`L R U D` steps on an 8×8 binary board. Acceptance should imply every
step stays on an orthogonally adjacent floor cell without wrapping and
the final index equals the goal. Defer shortest-path optimality.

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
