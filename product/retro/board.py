"""Crossing board-v1 validation and deterministic data formats."""

from collections import deque
import hashlib
import json
import struct

import crossing


PROFILE = dict(schema="board-v1", template="crossing-v1", width=8, height=8)
# Row and column offsets in shortest-route tie-breaking order.
STEPS = {"L": (0, -1), "R": (0, 1), "U": (-1, 0), "D": (1, 0)}
MOVE_LIMIT = 256
SAMPLE = dict(PROFILE, start=0, goal=63, cells=[
    "...#....",
    ".#.#.##.",
    ".#...#..",
    ".###.#.#",
    "...#...#",
    "##.###.#",
    "...#...#",
    ".###.#..",
])
TEMPLATE = crossing.template()
RESOURCE = b"res://board.json"
BASE = 160
JSON_LIMIT = 2048
PACK_LIMIT = 352


class Refusal(ValueError):
    """A stable diagnostic for data outside the profile."""


def check(board):
    shortest_route(board)
    return board


def shortest_route(board):
    """Validate a board and return one shortest sequence of floor steps."""
    if type(board) is not dict or board.keys() != SAMPLE.keys():
        raise Refusal("board_fields")
    for key, expected in PROFILE.items():
        if type(board[key]) is not type(expected) or board[key] != expected:
            raise Refusal("board_profile")
    rows = board["cells"]
    if (type(rows) is not list or len(rows) != 8 or
            any(type(row) is not str or len(row) != 8 or set(row) - {".", "#"}
                for row in rows)):
        raise Refusal("board_cells")
    cells = "".join(rows)
    start, goal = board["start"], board["goal"]
    if start == goal or any(type(i) is not int or not 0 <= i < 64 or cells[i] != "."
                            for i in (start, goal)):
        raise Refusal("board_endpoints")

    seen = {start}
    # Unit costs and FIFO order make the first visit to a cell shortest.
    pending = deque([(start, "")])
    while pending:
        i, route = pending.popleft()
        if i == goal:
            return route
        y, x = divmod(i, 8)
        for step, (dy, dx) in STEPS.items():
            row, col = y + dy, x + dx
            if 0 <= col < 8 and 0 <= row < 8:
                j = row * 8 + col
                if j not in seen and cells[j] == ".":
                    seen.add(j)
                    pending.append((j, route + step))
    raise Refusal("no_route")


def replay(board, moves):
    """Check one complete solution on a previously validated Crossing board."""
    if not 1 <= len(moves) <= MOVE_LIMIT:
        raise Refusal("moves_length")
    if any(step not in STEPS for step in moves):
        raise Refusal("invalid_direction")

    width = board["width"]
    position = board["start"]

    def result(completed, reason=None, failure=None):
        return dict(valid=reason is None, reason=reason, completed_moves=completed,
                    final_position=position, first_failure=failure)

    for completed, direction in enumerate(moves):
        if position == board["goal"]:
            return result(completed, "after_goal", dict(move=completed + 1, direction=direction))
        row, column = divmod(position, width)
        dy, dx = STEPS[direction]
        row += dy
        column += dx
        if not (0 <= row < board["height"] and 0 <= column < width):
            return result(completed, "out_of_bounds",
                          dict(move=completed + 1, direction=direction,
                               index=None, row=row, column=column))
        target = row * width + column
        if board["cells"][row][column] == "#":
            return result(completed, "blocked", dict(move=completed + 1, direction=direction,
                                                     index=target, row=row, column=column))
        position = target

    return result(len(moves), None if position == board["goal"] else "unfinished")


def unique_fields(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise Refusal("duplicate_field")
    return obj


def from_json(data):
    try:
        obj = json.loads(data.decode("utf-8"), object_pairs_hook=unique_fields)
    except Refusal:
        raise
    except (ValueError, RecursionError):
        raise Refusal("invalid_json") from None
    return check(obj)


def to_json(board):
    return json.dumps(check(board), sort_keys=True, separators=(",", ":")).encode()


def editable_json(board):
    return (json.dumps(check(board), sort_keys=True, indent=2) + "\n").encode()


def to_gba(board):
    check(board)
    payload = bytes([board["start"], board["goal"]])
    payload += bytes(ch == "#" for ch in "".join(board["cells"]))
    offset = crossing.BOARD
    return TEMPLATE[:offset] + payload + TEMPLATE[offset + len(payload):]


def from_gba(data):
    offset = crossing.BOARD
    if len(data) != crossing.SIZE:
        raise Refusal("gba_size")
    if data[:offset] != TEMPLATE[:offset] or data[offset + 66:] != TEMPLATE[offset + 66:]:
        raise Refusal("unknown_template")
    start, goal = data[offset:offset + 2]
    cells = data[offset + 2:offset + 66]
    if max(cells) > 1:
        raise Refusal("board_cells")
    flat = "".join(".#"[v] for v in cells)
    return check(dict(PROFILE, start=start, goal=goal,
                      cells=[flat[i:i + 8] for i in range(0, 64, 8)]))


def aligned(data, alignment):
    return data + bytes(-len(data) % alignment)


def pack_payload(payload):
    # Godot 4.3 PCK v2, standalone, one unencrypted resource at relative offset 0.
    path = aligned(RESOURCE, 4)
    header = struct.pack("<4s5IQ64xI", b"GDPC", 2, 4, 3, 0, 0, BASE, 1)
    directory = struct.pack("<I", len(path)) + path
    digest = hashlib.md5(payload, usedforsecurity=False).digest()
    directory += struct.pack("<QQ16sI", 0, len(payload), digest, 0)
    return aligned(header + directory, 32) + aligned(payload, 32)


def to_pck(board):
    return pack_payload(to_json(board))


def from_pck(data):
    # Never follow supplied paths or offsets. Reconstruct the complete envelope,
    # including padding and MD5, before interpreting any JSON.
    if len(data) != PACK_LIMIT:
        raise Refusal("pck_size")
    if data[:20] != struct.pack("<4s4I", b"GDPC", 2, 4, 3, 0):
        raise Refusal("pck_version")
    if any(data[20:24]) or any(data[152:156]):
        raise Refusal("pck_flags")
    size = struct.unpack_from("<Q", data, 128)[0]
    if not 0 < size <= len(data) - BASE:
        raise Refusal("pck_size")
    payload = data[BASE:BASE + size]
    expected = pack_payload(payload)
    if data[:136] != expected[:136] or data[152:] != expected[152:]:
        raise Refusal("pck_layout")
    if data[136:152] != expected[136:152]:
        raise Refusal("pck_digest")
    board = from_json(payload)
    if payload != to_json(board):
        raise Refusal("noncanonical_board")
    return board
