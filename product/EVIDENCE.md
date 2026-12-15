# Compare Crossing boards and shortest routes across GBA Godot packs and JSON

2026-12-15 · [Retro Harness guide](retro/README.md). Reviewed the preliminary
comparison and independently checked both manuals before editing.

- [Git diff](https://git-scm.com/docs/git-diff) accepts two filesystem
  paths with `--no-index`, implying `--exit-code` (0 equal, 1 different).
  Adopt the two paths. Keep exit 1 for rejected inputs so a valid edit
  always exits 0. Read `same_board` to test decoded equality.
- [OpenBSD cmp](https://man.openbsd.org/cmp.1) lists each difference
  with `-l`, using one-based decimal positions and octal values.
  This checks a rebuilt image byte by byte. Different envelopes obscure
  the board, so report zero-based row, column and index after decoding.
  Neither file comparison explains the effect of an edit on a route.

## Decision and local results

Authors can now compare the editable JSON to the original before packing
and check the rebuild with the same command. Reuse the bounded readers
and shortest route search. Report endpoints separately from wall edits
because moving a goal can change the distance. Rejected writing binary
patches for this read-only workflow. The marketing replay suggestion
belongs to the separate GB/GBC runtime. A targeted public search and
local product review found no existing Crossing comparison command.

- `python3 -B product/retro/smoke.py` exited 0 on Python 3.14.4.
  All nine format pairings agreed on the sample. Tests covered endpoint
  changes alone, 64 cell changes together, move deltas of −2 and +2,
  and preservation of both files. All 48 malformed fixtures gave the
  expected refusal reason and side in comparison. Extra output arguments
  exited 2. The shared reader now distinguishes missing files
  (`input_error`, exit 2) from directories (`regular_file_required`, exit 1).
- Replayed the guide in temporary storage. Opening cell 3 gave identical
  reports for edited JSON and rebuilt GBA. Directions changed at 14 moves
  each. Local GNU diffutils 3.12 `cmp -l` exited 1 with only `774 1 0`.
  Corrupting the first template byte on the right gave `unknown_template`
  on `after`, exit 1, with no file changes.
- A separate CLI sweep changed each of the 64 cells in isolation in both
  directions between JSON and GBA. All 128 comparisons located the sole
  edit while both routes stayed `R`. This covers selected adjacent endpoints.
- `python3 -B product/smoke.py` passed with Lean 4.36.0 (38 → 36 bytes,
  result 8192 and refusals). `node product/nes/smoke.js` passed on
  Node v26.13.1 (16 accepted and 63 refused).

Only Crossing v1 boards qualify. Equal boards say nothing about engine
behavior. No input was mounted or executed. No Lean proof covers this
comparison or CLI. Full verification and commit remain external.

**Research request** — for two 64-cell binary vectors, prove that
scanning indices 0 through 63 yields each unequal index exactly once
in ascending order and omits all equal positions. Keep decoding and
route calculation outside the statement. No new transform is needed.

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
