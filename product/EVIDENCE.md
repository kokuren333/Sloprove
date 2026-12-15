# Round trip an original GBA maze through a Godot board data pack

2026-12-15 · [Retro Harness v0.1](retro/README.md). Reviewed the preliminary
comparison and checked these primary works before editing.

- [Godot 4.3 stable PCKPacker](https://github.com/godotengine/godot/blob/4.3-stable/core/io/pck_packer.cpp)
  defaults to 32-byte alignment. `flush` pads UTF-8 paths to four bytes,
  writes 64-bit relative offsets and lengths, and pads even the final file.
  [PackedSourcePCK](https://github.com/godotengine/godot/blob/4.3-stable/core/io/file_access_pack.cpp)
  adds the data base to the entry offset and rejects unsupported format
  versions. We pin format 2 and engine 4.3.0, reconstruct the single-entry
  directory and check every byte including MD5 and padding. A readable pack
  alone says nothing about board semantics or authorship.
- [devkitPro gbafix v1.05](https://github.com/devkitPro/gba-tools/blob/master/src/gbafix.c)
  computes `HeaderComplement` as the low byte of minus 0x19 minus the sum
  over 0xA0 through 0xBC. Its `-p` option pads to a power of two with 0xFF.
  A changed game instruction or board can leave that complement intact.
  Use a fixed 1,024-byte template and compare every byte outside the
  66-byte board. No header repair or extra padding is accepted.
- [mGBA 0.10.5 GBAIsROM](https://github.com/mgba-emu/mgba/blob/0.10.5/src/gba/gba.c)
  checks 0xEA at byte 3 and 0x96 at 0xB2 on its ordinary cartridge path.
  Recognition does not establish BIOS boot. The generated game leaves
  logo bytes zero and targets direct cartridge entry only.

## Decision and local results

No matching harness appeared in this checkout or the targeted public
search. Unpublished work remains unknown. Used the handoff's first-use
priority for a cold offline CLI test. The marketing replay suggestion
concerns the separate GB/GBC runtime and remains with that lane.

Export only canonical `board-v1` JSON as `res://board.json` and rebuild
from the local `crossing-v1` source. Rejected embedding a recovery ROM
because it could mask a broken board decoder. Each endpoint has its own
byte, followed by 64 row-major floor or wall bytes. Require a walkable
route and fresh output names.

- `python3 -B product/retro/smoke.py` exited 0 on Python 3.14.4. A fresh
  GBA → PCK → GBA yielded 1,024 → 352 → 1,024 bytes with identical ROMs.
  Re-export and unchanged JSON repacking reproduced the pack. Opening
  (3, 0) changed exactly byte 0x305 from 1 to 0. An independent directory
  read found 185 JSON bytes. The CLI accepted a second level with a
  2,048-byte JSON input and refused 48 invalid files without output,
  including truncation, changed instructions, extra entries, encryption
  flags, bad offsets, invalid cells with a correct MD5 and a blocked goal
  route. Existing destinations survived. All six guide actions passed in
  temporary storage.
- Additional in-memory checks round-tripped all 4,032 ordered distinct
  endpoint pairs on an open board. Packed JSON spanned 184–186 bytes.
  Flipping bit zero separately at all 958 fixed ROM positions gave
  `unknown_template` each time.
- One-off local LLVM disassembly decoded all 67 ARM instructions. A small
  independent instruction model on the generated source fixture checked
  tile colors, blocked moves, edge handling, reaching the goal, movement
  lock, reset and the shortcut. These development checks are outside
  the portable smoke test. No engine, emulator, stock BIOS or physical
  console was run. A compatible Godot host is still required.
- `python3 -B product/smoke.py` exited 0 with Lean 4.36.0. The optimizer
  folded 38 to 36 bytes with result 8192 and passed its refusal checks.
  `node product/nes/smoke.js` exited 0 with Node 26.13.1, 16 accepted and
  63 refused cases through both byte and Blob interfaces. Some shell
  invocations printed sandbox stream warnings without failing.

No supplied code was executed. No Lean proof covers the harness, game,
pack compatibility or CLI. Full verification and commit remain external.

**Research request** — prove decode after encode for a 66-byte record with
two bounded endpoint bytes and 64 binary cells. For a legal change at
index i below 64, prove bytes other than 2 + i are unchanged. Keep route
search, file envelopes and gameplay outside this first lemma.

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
