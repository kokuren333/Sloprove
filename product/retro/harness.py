"""Sloprove Retro Harness v0.1. Inspect, compare or convert Crossing v1 boards."""

import argparse
import json
from pathlib import Path
import stat
import sys

import board
import crossing


READERS = {
    ".gba": (crossing.SIZE, board.from_gba),
    ".pck": (board.PACK_LIMIT, board.from_pck),
    ".json": (board.JSON_LIMIT, board.from_json),
}
ACTIONS = {
    "export": ("Crossing GBA to data PCK", ".gba", board.to_pck),
    "import": ("data PCK to Crossing GBA", ".pck", board.to_gba),
    "unpack": ("data PCK to editable JSON", ".pck", board.editable_json),
    "pack": ("edited JSON to data PCK", ".json", board.to_pck),
}


def read_input(path, suffix):
    if suffix not in READERS:
        raise board.Refusal("unsupported_extension")
    limit, read = READERS[suffix]
    if not stat.S_ISREG(path.stat().st_mode):
        raise board.Refusal("regular_file_required")
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise board.Refusal("too_large")
    return read(data), len(data)


def route_report(level):
    route = board.shortest_route(level)
    return dict(start=level["start"], goal=level["goal"],
                shortest_moves=len(route), directions=route)


def previous_route(first, after):
    """Check the generated before route against the edited floor cells."""
    if first["start"] != after["start"] or first["goal"] != after["goal"]:
        return dict(valid=None, reason="endpoints_changed", completed_moves=0,
                    first_failure=None)

    # Same grid and endpoints. The original BFS steps stay in bounds and
    # end at the same goal unless a new wall interrupts the route.
    width = after["width"]
    row, column = divmod(after["start"], width)
    for move, direction in enumerate(first["directions"], start=1):
        dy, dx = board.STEPS[direction]
        row += dy
        column += dx
        if after["cells"][row][column] == "#":
            return dict(valid=False, reason="blocked", completed_moves=move - 1,
                        first_failure=dict(move=move, direction=direction,
                                           index=row * width + column, row=row, column=column))
    return dict(valid=True, reason=None, completed_moves=len(first["directions"]),
                first_failure=None)


def compare(before, after):
    endpoints = {key: dict(before=before[key], after=after[key])
                 for key in ("start", "goal") if before[key] != after[key]}
    cells = []
    for row, (old, new) in enumerate(zip(before["cells"], after["cells"])):
        for column, (a, b) in enumerate(zip(old, new)):
            if a != b:
                cells.append(dict(index=row * board.PROFILE["width"] + column,
                                  row=row, column=column, before=a, after=b))
    first, second = route_report(before), route_report(after)
    return dict(same_board=before == after, changed_endpoints=endpoints,
                changed_cells=cells, before=first, after=second,
                previous_route=previous_route(first, after),
                move_delta=second["shortest_moves"] - first["shortest_moves"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    sample = commands.add_parser("sample", help="create the original Crossing GBA")
    sample.add_argument("output", type=Path)
    inspect = commands.add_parser(
        "inspect", help="report a shortest route without writing files",
        description="Read a Crossing .gba (1024 bytes), .pck (352 bytes) or .json (up to 2048 bytes).")
    inspect.add_argument("input", type=Path)
    diff = commands.add_parser(
        "compare", help="compare boards and check the old route without writing files",
        description="Compare two Crossing boards in any mix of .gba (1024 bytes), "
                    ".pck (352 bytes) and .json (up to 2048 bytes). "
                    "Valid pairs exit 0. Check same_board for equality and previous_route "
                    "for the first blocked move. Replay skips changed endpoints.")
    diff.add_argument("before", type=Path)
    diff.add_argument("after", type=Path)
    for action, (help_text, suffix, _) in ACTIONS.items():
        limit, _ = READERS[suffix]
        cmd = commands.add_parser(action, help=help_text,
                                  description=f"{help_text}. Input limit {limit} bytes.")
        cmd.add_argument("input", type=Path)
        cmd.add_argument("output", type=Path)
    args = parser.parse_args()
    size = 0
    context = {}
    try:
        if args.action == "compare":
            context["side"] = "before"
            before, _ = read_input(args.before, args.before.suffix.lower())
            context["side"] = "after"
            after, _ = read_input(args.after, args.after.suffix.lower())
            print(json.dumps(dict(status="accepted", action="compare", **board.PROFILE,
                                  **compare(before, after))))
            return 0
        if args.action == "inspect":
            level, _ = read_input(args.input, args.input.suffix.lower())
            print(json.dumps(dict(status="accepted", action="inspect", **board.PROFILE,
                                  **route_report(level))))
            return 0
        if args.action == "sample":
            result = board.to_gba(board.SAMPLE)
        else:
            _, suffix, write = ACTIONS[args.action]
            level, size = read_input(args.input, suffix)
            result = write(level)
    except board.Refusal as exc:
        print(json.dumps(dict(status="refused", reason=str(exc), **context)))
        return 1
    except OSError:
        print(json.dumps(dict(status="error", reason="input_error", **context)))
        return 2

    try:
        with args.output.open("xb") as stream:
            stream.write(result)
    except OSError as exc:
        reason = "output_exists" if isinstance(exc, FileExistsError) else "output_error"
        print(json.dumps(dict(status="error", reason=reason)))
        return 2
    print(json.dumps(dict(status="accepted", action=args.action, input_bytes=size,
                          output_bytes=len(result), **board.PROFILE)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
