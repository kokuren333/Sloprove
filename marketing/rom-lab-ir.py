"""Check a ROM Lab logic.json candidate list on stdin without loading a game."""

import json
import operator
import sys


LIMIT = 65536
OPS = (operator.and_, operator.xor, operator.or_)
INPUTS = bytes(range(256))
SIMPLE = {INPUTS: "i", bytes(256): "z", b"\xff" * 256: "f"}


def unique_fields(pairs):
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError("duplicate field")
    return record


def inspect_ir(raw):
    if len(raw) > LIMIT:
        raise ValueError("input exceeds 65536 bytes")
    rows = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_fields)
    if not isinstance(rows, list) or len(rows) > 768:
        raise ValueError("expected an array of up to 768 candidates")

    seen = set()
    simple = []
    for index, row in enumerate(rows):
        if not isinstance(row, dict) or row.keys() != {"key", "op", "k", "plan"}:
            raise ValueError(f"row {index} needs key, op, k and plan")
        key, op, k = row["key"], row["op"], row["k"]
        if any(type(n) is not int for n in (key, op, k)):
            raise ValueError(f"row {index} needs integer key, op and k")
        if not (0 <= op < len(OPS) and 0 <= k <= 255 and key == 256 * op + k):
            raise ValueError(f"row {index} has invalid operands or key")
        if key in seen:
            raise ValueError(f"duplicate key {key}")
        seen.add(key)

        # Classify the whole truth table independently of selector branches.
        outputs = bytes(OPS[op](x, k) for x in INPUTS)
        expected = SIMPLE.get(outputs, "d")
        if row["plan"] != expected:
            raise ValueError(f"key {key} expected plan {expected}")
        if expected != "d":
            simple.append(key)

    return {
        "candidates": len(rows),
        "byte_cases": len(rows) * 256,
        "simplifiable_keys": sorted(simple),
        "runtime_hits": None,
    }


if __name__ == "__main__":
    try:
        result = inspect_ir(sys.stdin.buffer.read(LIMIT + 1))
    except (ValueError, RecursionError) as error:
        sys.exit(f"invalid IR: {error}")
    print(json.dumps(result))
