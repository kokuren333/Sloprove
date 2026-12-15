# Sloprove Retro Harness v0.1

Export the board from **Crossing**, an original GBA maze, as a Godot 4.3
data pack. Edit the maze in JSON and rebuild a new GBA image. Only the
Crossing v1 template is supported. The pack contains one board and needs
a compatible host for gameplay in Godot.

## Try it offline

From a clean checkout at the repository root, use Python 3.9+ with standard
library MD5 support and a writable `product/retro/`. No assembler, engine,
emulator, network, prior build or game download is needed.

```sh
python3 -B product/retro/smoke.py
```

This runs the actual CLI in fresh temporary storage, checks byte equality
and an edit at offset `0x305`, tests refusals and cleans up. To keep your own
files, run these commands with fresh output names.

```sh
python3 -B product/retro/harness.py sample product/retro/maze.gba
python3 -B product/retro/harness.py export product/retro/maze.gba product/retro/maze.pck
python3 -B product/retro/harness.py import product/retro/maze.pck product/retro/copy.gba
python3 -B product/retro/harness.py unpack product/retro/maze.pck product/retro/maze.json
```

Expect **1,024 → 352 → 1,024 bytes** and identical GBA files. In
`maze.json`, change the first row from `"...#...."` to `"........"`
to open a shortcut. Save as UTF-8, then run

```sh
python3 -B product/retro/harness.py pack product/retro/maze.json product/retro/edit.pck
python3 -B product/retro/harness.py import product/retro/edit.pck product/retro/edit.gba
```

Only the fourth cell byte changes from 1 to 0. To design a new level, keep
the template fields, edit the rows and endpoints, and repeat with fresh
names. Keep generated files out of source control.

## Board contract

[The sample](board.py) defines all seven required fields. Duplicate and
extra fields are refused. Input JSON may be formatted for editing.

| Field | Value |
| --- | --- |
| `schema`, `template` | Exact strings `board-v1`, `crossing-v1` |
| `width`, `height` | Integer 8 each |
| `cells` | Eight strings of eight characters, top row first, left to right. Dot is floor and hash is wall. |
| `start`, `goal` | Distinct floor indices from 0 through 63, integers only. Index = 8 × row + column, counting from zero. |

A path of orthogonal floor steps must connect start to goal. Edges never
wrap. The [GBA game](crossing.py) uses a direction press followed by release
for each step. Move amber to mint. White signals a win and locks movement.
Start resets the board. The image targets direct ARM cartridge entry with
the BIOS logo check skipped. The logo area is blank. Stock BIOS boot,
hardware and emulator playback are outside the tested scope.

## File profiles and refusal

| Input | Accepted layout |
| --- | --- |
| GBA | Exactly 1,024 bytes. Start at `0x300`, goal at `0x301`, then 64 row-major bytes from `0x302` through `0x341` (0 floor, 1 wall). All other bytes must match the generated template including its header, program, version tag and padding. |
| PCK | Exactly 352 bytes. Standalone little-endian Godot 4.3.0 format 2, zero flags, one file `res://board.json`, data base 160, relative offset 0, MD5 of the unpadded resource, zero padding to 32 bytes. |
| Editable JSON | Up to 2,048 bytes, UTF-8 without BOM. The packed form uses sorted keys, compact separators and no final newline. Its size ranges from 184 to 186 bytes. |

For a trusted host, the integration point is the JSON text at
`res://board.json`. Apply the board contract above and supply the host's own
drawing and movement logic. To return edits, save just that JSON and use
`pack`. General project exports, scripts, extra resources, encryption and
different pack layouts are unsupported. MD5 checks consistency only.
The harness never mounts a pack, executes an input, follows an archive
path, uploads data or recovers source. Never run untrusted packs.

Each action reads at most the corresponding cap plus one byte from a regular
file and creates its destination exclusively after validation. Success
exits 0 and reports the profile, action and byte counts as JSON. Refusals
exit 1 with a JSON reason and leave the destination untouched.

- `unknown_template` means a fixed byte differs. Start with `sample`.
- `pck_size`, `pck_version`, `pck_flags`, `pck_layout`, `pck_digest` or
  `noncanonical_board` mean the pack does not match this profile. Recreate
  it with `export` or `pack`.
- For `board_cells`, `board_endpoints` or `no_route`, check row lengths,
  characters and floor connectivity. For `too_large`, check the input cap.
- Usage and I/O errors exit 2. Usage goes to stderr. For `output_exists`
  choose a fresh name. A failed or interrupted write may leave a partial
  new file.

Checks here cover local data conversion. There is no Lean proof for this
tool or claim of behavioral equivalence between engines.
