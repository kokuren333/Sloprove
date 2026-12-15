"""Sloprove Retro Harness v0.1. Inspect or convert the Crossing v1 board."""

import argparse
import json
from pathlib import Path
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
    if not path.is_file():
        raise board.Refusal("regular_file_required")
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise board.Refusal("too_large")
    return read(data), len(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    sample = commands.add_parser("sample", help="create the original Crossing GBA")
    sample.add_argument("output", type=Path)
    inspect = commands.add_parser(
        "inspect", help="report a shortest route without writing files",
        description="Read a Crossing .gba (1024 bytes), .pck (352 bytes) or .json (up to 2048 bytes).")
    inspect.add_argument("input", type=Path)
    for action, (help_text, suffix, _) in ACTIONS.items():
        limit, _ = READERS[suffix]
        cmd = commands.add_parser(action, help=help_text,
                                  description=f"{help_text}. Input limit {limit} bytes.")
        cmd.add_argument("input", type=Path)
        cmd.add_argument("output", type=Path)
    args = parser.parse_args()
    size = 0
    try:
        if args.action == "inspect":
            level, _ = read_input(args.input, args.input.suffix.lower())
            route = board.shortest_route(level)
            print(json.dumps(dict(status="accepted", action="inspect", **board.PROFILE,
                                  start=level["start"], goal=level["goal"],
                                  shortest_moves=len(route), directions=route)))
            return 0
        if args.action == "sample":
            result = board.to_gba(board.SAMPLE)
        else:
            _, suffix, write = ACTIONS[args.action]
            level, size = read_input(args.input, suffix)
            result = write(level)
    except board.Refusal as exc:
        print(json.dumps(dict(status="refused", reason=str(exc))))
        return 1
    except OSError:
        print(json.dumps(dict(status="error", reason="input_error")))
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
