"""Offline black-box tests for the source-only Retro Harness. Run at repo root."""

import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


CLI = [sys.executable, "-B", "product/retro/harness.py"]
PROFILE = dict(schema="board-v1", template="crossing-v1", width=8, height=8)
ROWS = ["...#....", ".#.#.##.", ".#...#..", ".###.#.#",
        "...#...#", "##.###.#", "...#...#", ".###.#.."]
SAMPLE = dict(PROFILE, start=0, goal=63, cells=ROWS)


def invoke(action, *paths, reason=None, code=0):
    original = paths[0].read_bytes() if len(paths) == 2 and paths[0].is_file() else b""
    dst = paths[-1]
    prior = dst.read_bytes() if dst.is_file() else None
    proc = subprocess.run([*CLI, action, *paths], capture_output=True, timeout=10)
    assert proc.returncode == code and not proc.stderr, (action, proc)
    report = json.loads(proc.stdout)
    if original:
        assert paths[0].read_bytes() == original
    if code:
        assert report == dict(status="refused" if code == 1 else "error", reason=reason), report
        if prior is None:
            assert not dst.exists()
        else:
            assert dst.read_bytes() == prior
        return
    output = dst.read_bytes()
    assert report == dict(status="accepted", action=action, input_bytes=len(original),
                          output_bytes=len(output), **PROFILE), report
    return output


def read_only(action, path, *args, code):
    original = path.read_bytes() if path.is_file() else None
    files = set(path.parent.iterdir())
    proc = subprocess.run([*CLI, action, path, *args], capture_output=True, timeout=10)
    assert proc.returncode == code and not proc.stderr, proc
    assert set(path.parent.iterdir()) == files
    if original is not None:
        assert path.read_bytes() == original
    return json.loads(proc.stdout)


def inspect(path, reason=None):
    report = read_only("inspect", path, code=1 if reason else 0)
    if reason:
        assert report == dict(status="refused", reason=reason), report
    return report


def replay(path, moves, start, goal, completed, position, reason=None, failure=None):
    report = read_only("replay", path, moves, code=1 if reason else 0)
    assert report == dict(status="refused" if reason else "accepted", action="replay",
                          **PROFILE, start=start, goal=goal, valid=reason is None,
                          reason=reason, completed_moves=completed,
                          final_position=position, first_failure=failure), report


def compare(before, after, *, side=None, reason=None, code=0):
    originals = {p: p.read_bytes() for p in (before, after) if p.is_file()}
    files = set(before.parent.iterdir())
    proc = subprocess.run([*CLI, "compare", before, after], capture_output=True, timeout=10)
    assert proc.returncode == code and not proc.stderr, proc
    assert set(before.parent.iterdir()) == files
    assert all(p.read_bytes() == data for p, data in originals.items())
    report = json.loads(proc.stdout)
    if code:
        assert report == dict(status="refused" if code == 1 else "error",
                              side=side, reason=reason), report
    return report


def comparison(before, after, delta, cells=(), *, failure=None, **endpoints):
    def route(start, goal, directions):
        return dict(start=start, goal=goal, shortest_moves=len(directions),
                    directions=directions)

    if endpoints:
        previous = dict(valid=None, reason="endpoints_changed", completed_moves=0,
                        first_failure=None)
    elif failure:
        previous = dict(valid=False, reason="blocked", completed_moves=failure["move"] - 1,
                        first_failure=failure)
    else:
        previous = dict(valid=True, reason=None, completed_moves=len(before[2]),
                        first_failure=None)
    return dict(status="accepted", action="compare", **PROFILE,
                same_board=not cells and not endpoints, changed_endpoints=endpoints,
                changed_cells=list(cells), before=route(*before), after=route(*after),
                move_delta=delta, previous_route=previous)


def check_route(level, expected, *paths):
    for path in paths:
        report = inspect(path)
        assert report == dict(status="accepted", action="inspect", **PROFILE,
                              start=level["start"], goal=level["goal"],
                              shortest_moves=len(expected), directions=expected), report
        # Replay flat offsets independently and reject a horizontal row crossing.
        pos = level["start"]
        for step in report["directions"]:
            assert pos != level["goal"]
            new = pos + {"L": -1, "R": 1, "U": -8, "D": 8}[step]
            assert 0 <= new < 64 and abs(new % 8 - pos % 8) <= 1
            assert level["cells"][new // 8][new % 8] == "."
            pos = new
        assert pos == level["goal"]


def inspect_pack(pack, expected):
    # Walk the Godot 4.3 directory independently of the writer.
    assert len(pack) == 352
    assert struct.unpack_from("<4s5I", pack) == (b"GDPC", 2, 4, 3, 0, 0)
    base, = struct.unpack_from("<Q", pack, 24)
    assert base == 160 and pack[32:96] == bytes(64)
    count, length = struct.unpack_from("<II", pack, 96)
    assert count == 1 and pack[104:104 + length] == b"res://board.json"
    offset, size, digest, flags = struct.unpack_from("<QQ16sI", pack, 104 + length)
    assert offset == flags == 0 and pack[140 + length:base] == bytes(4)
    payload = pack[base + offset:base + offset + size]
    assert digest == hashlib.md5(payload, usedforsecurity=False).digest()
    assert pack[base + size:] == bytes((-size) % 32)
    assert payload == json.dumps(expected, sort_keys=True, separators=(",", ":")).encode()
    return payload


def with_payload(pack, payload):
    # Give invalid JSON and invalid boards a matching digest and directory size.
    result = bytearray(pack)
    struct.pack_into("<Q", result, 128, len(payload))
    result[136:152] = hashlib.md5(payload, usedforsecurity=False).digest()
    result[160:] = payload.ljust(192, b"\0")
    return bytes(result)


def changed(data, offset, value):
    return data[:offset] + bytes([value]) + data[offset + 1:]


def check_detour(root):
    text = root / "detour.JSON"
    clear = dict(PROFILE, start=0, goal=2, cells=["........"] * 8)
    detour = dict(clear, cells=[".#......"] + ["........"] * 7)
    for name, level, route in [("detour", detour, "DRRU"), ("clear", clear, "RR")]:
        text.write_bytes(json.dumps(level).encode())
        pack, rom = root / (name + ".pck"), root / (name + ".gba")
        invoke("pack", text, pack)
        invoke("import", pack, rom)
        check_route(level, route, text, pack, rom)

    long_way, direct = (0, 2, "DRRU"), (0, 2, "RR")
    wall = root / "wall.json"
    wall.write_bytes(json.dumps(detour).encode())
    opened = comparison(
        long_way, direct, -2, [dict(index=1, row=0, column=1, before="#", after=".")])
    closed = comparison(
        direct, long_way, 2, [dict(index=1, row=0, column=1, before=".", after="#")],
        failure=dict(move=1, direction="R", index=1, row=0, column=1))
    assert compare(root / "detour.pck", text) == opened
    assert compare(text, root / "detour.gba") == closed
    assert compare(wall, text) == opened
    assert compare(text, wall) == closed
    text.write_bytes(json.dumps(dict(clear, start=1)).encode())
    assert compare(root / "clear.pck", text) == comparison(
        direct, (1, 2, "R"), -1, start=dict(before=0, after=1))
    text.write_bytes(json.dumps(dict(clear, goal=1)).encode())
    assert compare(root / "clear.pck", text) == comparison(
        direct, (0, 1, "R"), -1, goal=dict(before=2, after=1))

    # Isolate start with walls at 1 and 8, leaving a diagonal floor at 9.
    blocked = dict(clear, cells=[".#......", "#......."] + ["........"] * 6)
    payload = json.dumps(blocked, sort_keys=True, separators=(",", ":")).encode()
    text.write_bytes(payload)
    inspect(text, "no_route")
    compare(root / "clear.gba", text, side="after", reason="no_route", code=1)
    pack, rom = root / "blocked.pck", root / "blocked.gba"
    pack.write_bytes(with_payload((root / "detour.pck").read_bytes(), payload))
    rom.write_bytes(changed((root / "detour.gba").read_bytes(), 770 + 8, 1))
    inspect(pack, "no_route")
    inspect(rom, "no_route")

    # Even on open ground, adjacent indices across a row break are eight moves apart.
    edge = dict(clear, start=8, goal=7)
    text.write_bytes(json.dumps(edge).encode())
    check_route(edge, "RRRRRRRU", text)
    unknown = root / "level.bin"
    unknown.write_bytes(text.read_bytes())
    inspect(unknown, "unsupported_extension")
    compare(unknown, text, side="before", reason="unsupported_extension", code=1)
    compare(text, root / "missing.gba", side="after", reason="input_error", code=2)
    compare(text, pack, side="after", reason="no_route", code=1)
    assert compare(root / "clear.gba", text) == comparison(
        direct, (8, 7, "RRRRRRRU"), 6,
        start=dict(before=0, after=8), goal=dict(before=2, after=7))


def check_saved_solutions(root):
    # Both shortest routes work initially. The edit spares only the BFS choice.
    boards = []
    for name, row in [("tied", "........"), ("single", "#.......")]:
        text, pack, rom = (root / (name + ext) for ext in (".json", ".pck", ".gba"))
        level = dict(PROFILE, start=0, goal=9, cells=["........", row] + ["........"] * 6)
        text.write_bytes(json.dumps(level).encode())
        invoke("pack", text, pack)
        invoke("import", pack, rom)
        boards.append((text, pack, rom))

    before, after = boards
    route = (0, 9, "RD")
    assert compare(before[2], after[1]) == comparison(
        route, route, 0, [dict(index=8, row=1, column=0, before=".", after="#")])
    for original, edited in zip(before, after):
        replay(original, "RD", 0, 9, 2, 9)
        replay(edited, "RD", 0, 9, 2, 9)
        replay(original, "DR", 0, 9, 2, 9)
        replay(edited, "DR", 0, 9, 0, 0, "blocked",
               dict(move=1, direction="D", index=8, row=1, column=0))

    text, pack, rom = after
    replay(rom, "RL" * 127 + "RD", 0, 9, 256, 9)
    replay(pack, "RL" * 127 + "DU", 0, 9, 254, 0, "blocked",
           dict(move=255, direction="D", index=8, row=1, column=0))
    replay(text, "R", 0, 9, 1, 1, "unfinished")
    replay(pack, "RDUD", 0, 9, 2, 9, "after_goal", dict(move=3, direction="U"))
    for moves, position, row, column in [
        ("RLU", 0, -1, 0), ("DL", 8, 1, -1),
        ("R" * 8, 7, 0, 8), ("D" * 8, 56, 8, 0),
    ]:
        replay(before[0], moves, 0, 9, len(moves) - 1, position, "out_of_bounds",
               dict(move=len(moves), direction=moves[-1], index=None, row=row, column=column))

    for moves, reason in [("", "moves_length"), ("RL" * 128 + "R", "moves_length"),
                          ("rd", "invalid_direction"), ("R D", "invalid_direction"),
                          ("RD1", "invalid_direction"), ("DX", "invalid_direction")]:
        assert read_only("replay", text, moves, code=1) == dict(status="refused", reason=reason)
    assert read_only("replay", root / "missing.pck", "RD", code=2) == dict(
        status="error", reason="input_error")
    extra = root / "unexpected.json"
    usage = subprocess.run([*CLI, "replay", text, "RD", extra], capture_output=True, timeout=10)
    assert usage.returncode == 2 and not usage.stdout and usage.stderr and not extra.exists()


def check_multiple_walls(root):
    # In row-major order 53 comes first, but the old route hits 61 first.
    first, second = root / "open.json", root / "two-walls.json"
    level = dict(PROFILE, start=63, goal=45, cells=["........"] * 8)
    first.write_bytes(json.dumps(level).encode())
    level["cells"][6:] = [".....#..", ".....#.."]
    second.write_bytes(json.dumps(level).encode())
    assert compare(first, second) == comparison(
        (63, 45, "LLUU"), (63, 45, "LUUL"), 0,
        [dict(index=53, row=6, column=5, before=".", after="#"),
         dict(index=61, row=7, column=5, before=".", after="#")],
        failure=dict(move=2, direction="L", index=61, row=7, column=5))


def check_all_cells(root):
    # Opposite halves are walkable. Both routes spell R, but every cell differs.
    first, second = root / "top.json", root / "bottom.json"
    rows = ["........"] * 4 + ["########"] * 4
    first.write_bytes(json.dumps(dict(SAMPLE, start=0, goal=1, cells=rows)).encode())
    second.write_bytes(json.dumps(dict(SAMPLE, start=32, goal=33, cells=rows[::-1])).encode())
    changes = [dict(index=i, row=i // 8, column=i % 8,
                    before="." if i < 32 else "#", after="#" if i < 32 else ".")
               for i in range(64)]
    assert compare(first, second) == comparison(
        (0, 1, "R"), (32, 33, "R"), 0, changes,
        start=dict(before=0, after=32), goal=dict(before=1, after=33))


def check(root):
    src, pack, dst = (root / name for name in ("my maze.gba", "board.pck", "copy.gba"))
    rom = invoke("sample", src)
    # Pin v1 including its instructions. Changing the game needs a new template.
    assert hashlib.sha256(rom).hexdigest() == (
        "364ecd6c4b89d1b45f47604df16d38b0ddd173ced3f704d447b1740b9572033d"
    )
    assert len(rom) == 1024 and rom[:4] == bytes.fromhex("2e 00 00 ea")
    assert rom[4:160] == bytes(156) and rom[178] == 0x96
    assert (sum(rom[160:190]) + 25) % 256 == 0
    assert rom[760:770] == b"BOARD\x01\x08\x08\x00\x3f"
    assert rom[770:834] == bytes(c == "#" for c in "".join(ROWS))
    pck = invoke("export", src, pack)
    payload = inspect_pack(pck, SAMPLE)
    assert len(payload) == 185 and invoke("import", pack, dst) == rom
    assert invoke("export", dst, root / "again.pck") == pck
    text = root / "board.json"
    editable = invoke("unpack", pack, text)
    assert json.loads(editable) == SAMPLE
    assert invoke("pack", text, root / "same.pck") == pck
    check_route(SAMPLE, "RRDDRRDDRRDDDR", text, pack, src)
    replay(src, "RLRRDDRRDDRRDDDR", 0, 63, 16, 63)
    original = (0, 63, "RRDDRRDDRRDDDR")
    for before in (src, pack, text):
        for after in (src, pack, text):
            assert compare(before, after) == comparison(original, original, 0)
    extra = root / "unused.gba"
    usage = subprocess.run([*CLI, "compare", src, pack, extra], capture_output=True, timeout=10)
    assert usage.returncode == 2 and not usage.stdout and usage.stderr and not extra.exists()

    # Open the wall at (3,0). Only cell 3 changes, including after re-export.
    edited = root / "edit.pck"
    edit_rom = root / "edit.gba"
    text.write_bytes(editable.replace(b"...#....", b"........"))
    new_pack = invoke("pack", text, edited)
    opened = dict(SAMPLE, cells=["........", *ROWS[1:]])
    inspect_pack(new_pack, opened)
    new_rom = invoke("import", edited, edit_rom)
    assert rom[773] == 1 and new_rom == changed(rom, 773, 0)
    assert invoke("export", edit_rom, root / "check.pck") == new_pack
    check_route(opened, "RRRRDDDDRRDDDR", text, edited, edit_rom)
    replay(edit_rom, "RRRRDDDDRRDDDR", 0, 63, 14, 63)
    replay(pack, "RRRRDDDDRRDDDR", 0, 63, 2, 2, "blocked",
           dict(move=3, direction="R", index=3, row=0, column=3))
    for after in (text, edited, edit_rom):
        assert compare(src, after) == comparison(
            original, (0, 63, "RRRRDDDDRRDDDR"), 0,
            [dict(index=3, row=0, column=3, before="#", after=".")])
        assert compare(after, src) == comparison(
            (0, 63, "RRRRDDDDRRDDDR"), original, 0,
            [dict(index=3, row=0, column=3, before=".", after="#")],
            failure=dict(move=3, direction="R", index=3, row=0, column=3))
    check_detour(root)
    check_saved_solutions(root)
    check_multiple_walls(root)
    check_all_cells(root)

    # A second, independently constructed board exercises two-digit starts.
    fresh = dict(SAMPLE, start=62, goal=10, cells=["........"] * 8)
    text.write_bytes(json.dumps(fresh).encode().ljust(2048))
    fresh_pack = root / "fresh.pck"
    inspect_pack(invoke("pack", text, fresh_pack), fresh)
    expected = rom[:768] + bytes([62, 10]) + bytes(64) + rom[834:]
    assert invoke("import", fresh_pack, root / "fresh.gba") == expected
    check_route(fresh, "LLLLUUUUUU", text, fresh_pack, root / "fresh.gba")

    count = 0

    def refuse(action, data, reason):
        nonlocal count
        path = root / "bad"
        path.write_bytes(data)
        invoke(action, path, root / "absent", code=1, reason=reason)
        assert path.read_bytes() == data
        suffix = {"export": ".gba", "import": ".pck", "unpack": ".pck", "pack": ".json"}[action]
        named = path.with_suffix(suffix)
        named.write_bytes(data)
        inspect(named, reason)
        assert read_only("replay", named, "RD", code=1) == dict(status="refused", reason=reason)
        if count % 2:
            compare(src, named, side="after", reason=reason, code=1)
        else:
            compare(named, pack, side="before", reason=reason, code=1)
        count += 1

    for offset in (0, 4, 189, 200, 761, 767, 834, 1023):
        refuse("export", changed(rom, offset, rom[offset] ^ 1), "unknown_template")
    refuse("export", rom[:-1], "gba_size")
    refuse("export", rom + b"\0", "too_large")
    refuse("export", changed(rom, 770, 2), "board_cells")
    refuse("export", changed(rom, 768, 3), "board_endpoints")
    refuse("export", changed(rom, 769, 64), "board_endpoints")
    refuse("export", changed(changed(rom, 771, 1), 778, 1), "no_route")

    for offset, value, reason in [
        (0, 0, "pck_version"), (4, 3, "pck_version"), (12, 4, "pck_version"),
        (20, 1, "pck_flags"), (152, 1, "pck_flags"), (24, 0, "pck_layout"),
        (96, 2, "pck_layout"), (100, 99, "pck_layout"), (104, 46, "pck_layout"),
        (120, 1, "pck_layout"), (127, 255, "pck_layout"), (135, 255, "pck_size"),
        (156, 1, "pck_layout"), (351, 1, "pck_layout"), (160, 0, "pck_digest"),
    ]:
        refuse("import", changed(pck, offset, value), reason)
    refuse("import", pck[:-1], "pck_size")
    refuse("import", pck + b"\0", "too_large")
    refuse("unpack", pck[:160], "pck_size")
    for bad, reason in [
        (b" " + payload, "noncanonical_board"),
        (payload.replace(b"crossing-v1", b"crossing-v2"), "board_profile"),
        (payload.replace(b"#", b"x", 1), "board_cells"),
        (payload.replace(b'"start":0', b'"start":3'), "board_endpoints"),
        (b"\xff" + payload[1:], "invalid_json"),
    ]:
        refuse("import", with_payload(pck, bad), reason)

    for patch, reason in [
        (dict(extra=1), "board_fields"), (dict(width=8.0), "board_profile"),
        (dict(start=False), "board_endpoints"), (dict(goal=0), "board_endpoints"),
        (dict(start=-1), "board_endpoints"), (dict(cells=ROWS[:-1]), "board_cells"),
        (dict(cells=["......."] * 8), "board_cells"),
        # The only apparent step wraps from the end of row 0 to row 1.
        (dict(start=7, goal=8, cells=["#######.", ".#######"] + ["########"] * 6),
         "no_route"),
    ]:
        refuse("pack", json.dumps(dict(SAMPLE, **patch)).encode(), reason)
    refuse("pack", b'{"goal":1,' + payload[1:], "duplicate_field")
    refuse("pack", b"[" * 2048, "invalid_json")
    refuse("pack", payload.ljust(2049), "too_large")
    invoke("pack", root, root / "absent", code=1, reason="regular_file_required")
    invoke("export", root / "missing.gba", root / "absent", code=2, reason="input_error")
    invoke("export", src, src, code=2, reason="output_exists")
    invoke("import", pack, dst, code=2, reason="output_exists")
    invoke("sample", src, code=2, reason="output_exists")
    assert src.read_bytes() == dst.read_bytes() == rom and pack.read_bytes() == pck
    print(f"PASS Crossing v1 | 1024 -> 352 -> 1024 bytes | edit at 0x305 | "
          f"routes 14 -> 14 and 4 -> 2 | previous route replay and first wall | "
          f"saved solutions up to 256 moves | comparisons up to 64 changes | "
          f"{count} invalid files refused by conversion, inspection, replay and comparison | "
          f"existing files preserved")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("smoke checks require Python assertions")
    with tempfile.TemporaryDirectory(dir="product/retro", prefix="smoke-") as tmp:
        check(Path(tmp))
