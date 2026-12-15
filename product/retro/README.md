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

This runs the actual CLI in fresh temporary storage, checks byte equality,
replays routes before and after edits, tests refusals and cleans up. To keep your own
files, run these commands with fresh output names.

```sh
python3 -B product/retro/harness.py sample product/retro/maze.gba
python3 -B product/retro/harness.py inspect product/retro/maze.gba
python3 -B product/retro/harness.py replay product/retro/maze.gba RLRRDDRRDDRRDDDR
python3 -B product/retro/harness.py export product/retro/maze.gba product/retro/maze.pck
python3 -B product/retro/harness.py compare product/retro/maze.gba product/retro/maze.pck
python3 -B product/retro/harness.py import product/retro/maze.pck product/retro/copy.gba
python3 -B product/retro/harness.py unpack product/retro/maze.pck product/retro/maze.json
```

Expect **1,024 → 352 → 1,024 bytes** and identical GBA files. The comparison
reports `"same_board": true` across the two formats. The shortest route
takes 14 moves. The saved solution above takes a two-step detour (`RL`)
and wins on move 16 at cell 63. In `maze.json`, open the wall at column 3 by changing
the first row from `"...#...."` to `"........"`. Save as UTF-8, then run

```sh
python3 -B product/retro/harness.py compare product/retro/maze.gba product/retro/maze.json
python3 -B product/retro/harness.py pack product/retro/maze.json product/retro/edit.pck
python3 -B product/retro/harness.py import product/retro/edit.pck product/retro/edit.gba
python3 -B product/retro/harness.py compare product/retro/maze.gba product/retro/edit.gba
```

Both comparisons report one changed cell at index 3, row 0, column 3
(`#` to `.`). Only GBA byte `0x305` changes from 1 to 0. The route changes from
`RRDDRRDDRRDDDR` to `RRRRDDDDRRDDDR`. Both take **14 moves**, the minimum
possible between opposite corners. The original route still works. Reverse
the comparison to see what happens when you close that wall again.

```sh
python3 -B product/retro/harness.py compare product/retro/edit.gba product/retro/maze.gba
```

The shortest distance stays the same, but the third right step now hits
the wall. Look for this `previous_route` value in the report.

```json
{
  "valid": false,
  "reason": "blocked",
  "completed_moves": 2,
  "first_failure": {"move": 3, "direction": "R", "index": 3, "row": 0, "column": 3}
}
```

Keep generated files out of source control.

## Check a saved solution

Use `replay BOARD MOVES` to check your own route after an edit. Supply one
Crossing v1 file (`.gba`, `.pck` or `.json`) and **1–256 uppercase letters**
from `LRUD` in one argument. Each letter must move one cell. Detours and
revisiting floor cells are allowed. The last letter must reach the goal
for the first time. The command reads the board and prints JSON without
writing files.

Try the same solution on the edited game and the original pack from above.
The first command wins. The second intentionally exits 1.

```sh
python3 -B product/retro/harness.py replay product/retro/edit.gba RRRRDDDDRRDDDR
python3 -B product/retro/harness.py replay product/retro/maze.pck RRRRDDDDRRDDDR
```

On the original board, `completed_moves` is 2 and `final_position` is
cell 2. The first failed move is `R` at move 3, targeting the wall at
index 3. Positions use zero-based row-major indices. Moves count from one.

| Exit | Result | `first_failure` |
| --- | --- | --- |
| 0 | `valid: true`, `reason: null`. The solution wins exactly on its last move. | null |
| 1 | `blocked` | Move, direction and wall index, row and column. |
| 1 | `out_of_bounds` | Move, direction and attempted row and column. The index is null. |
| 1 | `after_goal` | The first extra move and direction. The player stays at the goal. |
| 1 | `unfinished` | null. Every move worked but the player stopped short. |

These four failed solutions report `status: refused`, `valid: false` and
the last successful position (the start if no step succeeded). The board
must pass normal validation, including connectivity. Then the entire argument
is checked for length (`moves_length`) and alphabet (`invalid_direction`)
before walking. Input refusals exit 1 with only `status` and `reason`.
Missing arguments and I/O errors exit 2. This checks a solution from the
start. It does not simulate button timing, ignored presses or resets.

## Measure an edit

Use `compare BEFORE AFTER` with any two supported files, including two
of the same format. Each suffix selects its own decoder and size limit.
The command writes one JSON report to stdout and accepts no destination.
**Exit 0 means both boards were valid.** Read `same_board` to check equality.

| Field | Meaning |
| --- | --- |
| `same_board` | True when all cells and both endpoints match. File format and editable JSON spacing do not affect equality. |
| `changed_endpoints` | Only the changed keys (`start`, `goal`), each with `before` and `after` indices. Empty object if unchanged. |
| `changed_cells` | Up to 64 entries in row-major order with zero-based `index`, `row`, `column` and the `before` and `after` characters. |
| `before`, `after` | Each board's `start`, `goal`, `shortest_moves` and `directions`, as in `inspect`. |
| `move_delta` | After minus before in moves. Negative means shorter. Check for moved endpoints before attributing the difference to walls. |
| `previous_route` | Whether the exact `before.directions` still solve the edited board. A blocked route still exits 0 when both boards are valid. |

`compare` checks at most 63 steps of the single route selected by `inspect`.
Other solutions can break even if this one survives. Read `previous_route.valid` as follows.

- `true` means every step succeeded and reached the goal. `completed_moves`
  counts all original steps. Both `reason` and `first_failure` are null.
- `false` means `blocked`. Only successful steps count toward `completed_moves`.
  The first failed `move` counts from **one**. Its target cell uses the same
  zero-based coordinates as `changed_cells`.
- `null` means `endpoints_changed`. Replay is skipped if either endpoint
  moved, even for identical direction strings. `completed_moves` is zero
  and `first_failure` is null. See `changed_endpoints` for the new positions.

Inputs are checked left to right. The first refusal (exit 1) or input
error (exit 2) reports `side` (`before` or `after`) and `reason`. No partial
comparison is returned. A missing file with a supported suffix gives
`input_error`. An existing directory gives `regular_file_required`.

To try a shorter route, keep `start` at 0, set `goal` to 2 and make all eight
rows `"........"` except the first, `".#......"`. Save a second copy with
the wall at index 1 open. Comparing these JSON files gives `DRRU` → `RR`
and `"move_delta": -2`. The old four moves still work. Reverse the order
and the first `R` is blocked at index 1. Blocking both 1 and 8 isolates
the start and gives `no_route` with exit 1.

`inspect` takes one regular file and prints JSON to stdout. The final suffix
selects the decoder (`.gba`, `.pck` or `.json`, case insensitive). Unknown
or missing suffixes give `unsupported_extension`. The same board in any
supported format gives the same report with the profile, start, goal,
`shortest_moves` and `directions`. No destination is accepted or created.

Each letter moves one cell. Breadth-first search tries left, right, up,
then down (`L R U D`) in that order to break ties. Each search visits at
most 64 cells and returns at most 63 moves. Only a complete route counts.
The report measures board steps, excluding button releases and timing.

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

Each input read stops at the corresponding cap plus one byte. Commands
that write files create their destination exclusively after validation
and include input and output byte counts in the JSON report. Success
exits 0 and reports the profile and action. Refusals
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
