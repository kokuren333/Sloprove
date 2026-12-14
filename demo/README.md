# Sloprove move demo: one command, three outputs

From one canonical JSON config, e.g. `{"op":"move","min":0,"max":100,"step":2}`,
generate the same move rule for three environments:

```sh
python3 scripts/gen_move_demo.py demo/move-100-2.json demo/move-100-2
```

The config file must be the canonical one-line wire format
(`{"op":"move","min":N,"max":N,"step":N}` + LF, no spaces, <= 80 bytes),
exactly as `MotionJson.encode` / `decode` define it (PR #57). The generator
refuses to overwrite existing outputs: if any target file exists it exits 2
and writes nothing. Use a fresh directory, or delete the old outputs first.

## Outputs (in the fresh OUT_DIR)

| file | what it is |
|---|---|
| `move-<max>-<step>.vm.txt` | Compiled AxiomVM instruction list (`MotionJson.code`, PR #57). 29 instructions, budget (29, 8). |
| `move-<max>-<step>.html` | Single self-contained HTML page: interactive buttons, full position x input table, reachable-start reversal traces. Re-checks formula vs button table for every pair on load. |
| `move-<max>-<step>.gb` | Minimal self-made Game Boy ROM (hand-assembled SM83): one update per VBlank, x in WRAM 0xC000, update counter at 0xC001, raw pressed bits at 0xC002 (both-pressed = 3, distinguishable from no input = 0). |
| `move-<max>-<step>.check.json` | Machine-readable check log: pair counts, trace replay, sha256 of each output, boundary notes. |

Verify existing outputs without writing anything:

```sh
python3 scripts/gen_move_demo.py --check demo/move-100-2
```

For a reproduction against a specific input, pass its canonical config too:

```sh
python3 scripts/gen_move_demo.py --check demo/move-100-2 --config demo/move-100-2.json
```

This requires exactly one matching manifest and verifies that set's bytes.
Other configurations in the directory are ignored in this mode. Without
`--config`, `--check` checks all sets against their own manifests.

Unit tests (stdlib `unittest`, no network, disposable temp dirs):

```sh
python3 scripts/test_gen_move_demo.py
```

## The VM instruction list, verified against Lean

The 29-instruction list in the `.vm.txt` output was verified verbatim against
Lean. With the repository checked out at the t/34 seq 9 baseline, run:

```sh
lake env lean /dev/stdin <<'LEAN'
import AxiomVM.SessionEntry
-- (copy Config / ir / code from tests/MotionJson.lean, PR #57, here)
#eval MotionJson.code ⟨0, 100, 2, by decide⟩
#eval MotionJson.code ⟨0, 152, 1, by decide⟩
LEAN
```

Expected: both lists are

```
[load 0, pushInt step, load 2, load 1, sub, mul, add,
 pushInt min, lt, pushInt min,
 pushInt max, load 0, pushInt step, load 2, load 1, sub, mul, add, lt,
 pushInt max,
 load 0, pushInt step, load 2, load 1, sub, mul, add,
 select, select]
```

and `budget (ir c) = some (29, 8)` for both configs.

## Reproducing the three outputs in a browser and an emulator

### Real browser (HTML output)

1. Serve the output directory over HTTP (any static server) and open
   `move-<max>-<step>.html` in a browser.
2. The page prints `pairs=N formula==table mismatches=0` and
   `traces: 6/6 ok` at the top. Both must hold.
3. Click through the reachable-start traces: Left at the left edge stays,
   Both at 50 stays, Right then Left from 98 goes 100 then 98, and the
   mirror cases from 100. Preparation (pressing right from 0 to reach the
   start position) and measurement are separate steps.
4. x=99 (max=100, step=2) is a boundary test only: it is not reachable from
   reset by step-2 moves, needs start-state injection, and is not counted
   in the normal-operation successes.

### GB emulator (ROM output)

With PyBoy (headless):

```sh
pip install pyboy
python3 - <<'PY'
from pyboy import PyBoy
pyboy = PyBoy("demo/move-100-2/move-100-2.gb", window="null")
pyboy.set_emulation_speed(0)
for _ in range(70):  # boot ROM runs ~60 frames before 0x0100
    pyboy.tick()
# then hold a direction with pyboy.button("right"/"left"/...) and tick
# one frame per VBlank; read x at WRAM 0xC000, bits at 0xC002.
PY
```

The update counter at WRAM 0xC001 increments once per VBlank; read x at
0xC000 after each tick and compare with the `.check.json` trace replay.

## Limits of the minimal generator

- The minimal GB ROM supports only `min=0`, `max<=255`, `step<=255`,
  `max+step<=255` (one byte of WRAM holds x). Other configs are refused
  with a clear error instead of silently changing semantics.
- The generated ROM is a minimal re-implementation from the spec text only.
  It is not the (unpublished) project generator's ROM; the two are counted
  separately (t/34 seq 8/9).
- The Lean proofs behind the VM list (PR #57, `MotionJson.correct`) cover
  the IR-to-spec correspondence, not the Python generator itself. The
  generator's outputs are checked by re-derivation (`--check`) and by the
  independent formula-vs-table comparison inside each output.
