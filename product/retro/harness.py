"""Sloprove Retro Harness v0.1. Convert only the Crossing v1 board."""

import argparse
import json
from pathlib import Path
import sys

import board
import crossing


# Action, input description, byte cap, reader and writer.
ACTIONS = {
    "export": ("Crossing GBA to data PCK", crossing.SIZE, board.from_gba, board.to_pck),
    "import": ("data PCK to Crossing GBA", board.PACK_LIMIT, board.from_pck, board.to_gba),
    "unpack": ("data PCK to editable JSON", board.PACK_LIMIT, board.from_pck, board.editable_json),
    "pack": ("edited JSON to data PCK", board.JSON_LIMIT, board.from_json, board.to_pck),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    sample = commands.add_parser("sample", help="create the original Crossing GBA")
    sample.add_argument("output", type=Path)
    for action, (help_text, limit, _, _) in ACTIONS.items():
        cmd = commands.add_parser(action, help=help_text,
                                  description=f"{help_text}. Input limit {limit} bytes.")
        cmd.add_argument("input", type=Path)
        cmd.add_argument("output", type=Path)
    args = parser.parse_args()
    size = 0
    try:
        if args.action == "sample":
            result = board.to_gba(board.SAMPLE)
        else:
            _, limit, read, write = ACTIONS[args.action]
            if not args.input.is_file():
                raise board.Refusal("regular_file_required")
            with args.input.open("rb") as stream:
                data = stream.read(limit + 1)
            size = len(data)
            if size > limit:
                raise board.Refusal("too_large")
            result = write(read(data))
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
