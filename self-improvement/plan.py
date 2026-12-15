"""Host-only version 1 input. No proposal gives itself authority to run."""
import json
import re

NAMES = ("reference", "compact")
MAX_ITEMS = 64
LIMIT = 512
MIN_I64 = -(2**63)
MAX_I64 = 2**63 - 1
SOURCE = "1:i64:bool:x<7"


def bounded_source(source):
    # Only a signed input, Boolean result and one decimal literal.
    # Keep the intent decision separate, including for well-typed eight.
    if not re.fullmatch(r"1:i64:bool:x<[0-9]", source):
        raise ValueError("unsupported typed source")
    return source


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def parse(data, *, live, fuel):
    if live is not False or type(fuel) is not int or fuel != 2:
        raise ValueError("requires fresh dead scratch and fuel two")
    if type(data) is not bytes or not 0 < len(data) <= LIMIT or re.search(rb"[ \t\r\n]", data):
        raise ValueError("expected compact JSON up to 512 bytes")
    # No legal field name or symbol contains a bracket. Bound containers
    # before the recursive JSON decoder, including for malformed inputs.
    if data.count(b"{") != 1 or data.count(b"[") != 1:
        raise ValueError("expected exactly one object and one list")
    obj = json.loads(data.decode("utf-8"), object_pairs_hook=unique)
    if type(obj) is not dict or obj.keys() != {"v", "task", "threshold", "plan"}:
        raise ValueError("unexpected fields")
    if type(obj["v"]) is not int or obj["v"] != 1:
        raise ValueError("stale version")
    if (obj["task"] != "count_lt" or type(obj["threshold"]) is not int
            or obj["threshold"] != 7):
        raise ValueError("wrong intent")
    slots = obj["plan"]
    if type(slots) is not list or not 1 <= len(slots) <= 8:
        raise ValueError("invalid period")
    if any(name not in NAMES for name in slots):
        raise ValueError("unknown symbol")
    return bytes(NAMES.index(name) for name in slots)


def envelope(slots):
    obj = dict(v=1, task="count_lt", threshold=7, plan=[NAMES[i] for i in slots])
    return json.dumps(obj, separators=(",", ":")).encode("ascii")


def synthesize(visits):
    # Fold at the observed period. Specialize slots seen on multiple calls.
    if len(visits) != 8 or not any(visits):
        raise ValueError("empty profile")
    period = max(i + 1 for i, n in enumerate(visits) if n)
    return envelope([int(n >= 2) for n in visits[:period]])


def stream(threshold, tokens):
    if threshold != "7" or not 1 <= len(tokens) <= MAX_ITEMS:
        raise ValueError("require threshold 7 and 1 to 64 signed samples")
    if any(not re.fullmatch(r"-?[0-9]{1,19}", s) for s in tokens):
        raise ValueError("expected decimal samples")
    xs = tuple(map(int, tokens))
    if any(not MIN_I64 <= x <= MAX_I64 for x in xs):
        raise ValueError("sample outside signed RV64")
    return xs
