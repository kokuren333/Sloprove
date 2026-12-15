"""Offline control for three Crossing loads. No emulator or game files."""

from itertools import product
import sys


# Only cells reachable by RRR and one more direction are modeled.
# In all cases 0, 1, 2, 4 and 10 are floor. A and C differ below cell 3.
MARKS = {"A": ".#", "B": "##", "C": ".."}  # cells 3 and 11
HOSTS = ("godot", "gba")
LIMIT = 512


def walk(board, keys):
    floors = {0, 1, 2, 4, 10}
    floors.update(i for i, mark in zip((3, 11), MARKS[board]) if mark == ".")
    position = 0
    trace = [position]
    for key in keys:
        target = position + {"L": -1, "R": 1, "U": -8, "D": 8}[key]
        if target in floors:
            position = target
        trace.extend((position, position))  # press, release
    return tuple(trace)


def experiment():
    # Each host may use any build produced so far at each stage.
    histories = list(product(range(1), range(2), range(3)))
    latest = (0, 1, 2)
    print("synthetic | builds keys | last cells | missed by pair / expected (of 35)")
    for builds in ("ABA", "ABC"):
        for suffix in ("", "L", "R", "U", "D"):
            keys = "RRR" + suffix
            traces = [walk(board, keys) for board in builds]
            pair = expected = 0
            for left, right in product(histories, repeat=2):
                if left == right == latest:
                    continue
                a, b = ([traces[i] for i in history] for history in (left, right))
                pair += a == b
                expected += a == b == traces
            distinct = builds == "ABC" and suffix == "D"
            if (pair, expected) != ((5, 0) if distinct else (9, 3)):
                raise AssertionError("unexpected stale history count")
            print(builds, keys, "|", *(t[-1] for t in traces), "|", pair, "/", expected)


def check(builds, data):
    if len(data) > LIMIT or not data.isascii():
        raise ValueError("expected at most 512 ASCII bytes")
    lines = data.decode("ascii").splitlines()
    if len(lines) != 6:
        raise ValueError("expected six rows")
    for line, (stage, host) in zip(lines, product(range(1, 4), HOSTS)):
        label = f"{stage} {host}"
        fields = line.split()
        if len(fields) != 12 or fields[:2] != [str(stage), host]:
            raise ValueError(f"{label} requires two cell marks and nine positions")
        board = builds[stage - 1]
        if fields[2] != MARKS[board]:
            raise ValueError(f"{label} cells 3 and 11 should be {MARKS[board]}")
        for index, position in enumerate(walk(board, "RRRD")):
            if fields[index + 3] != str(position):
                event = "reset"
                if index:
                    edge = "press" if index % 2 else "release"
                    event = f"move {(index + 1) // 2} {edge}"
                raise ValueError(f"{label} {event} expected cell {position}")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        experiment()
    elif sys.argv[1:] in (["--check", "ABA"], ["--check", "ABC"]):
        try:
            check(sys.argv[2], sys.stdin.buffer.read(LIMIT + 1))
        except ValueError as error:
            sys.exit(str(error))
        print(sys.argv[2], "| six rows match | runtime origin unverified")
    else:
        sys.exit("usage: crossing-reload.py [--check ABA|ABC]")
