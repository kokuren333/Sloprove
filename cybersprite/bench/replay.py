"""Compare normalized 0 A.D. nonvisual diagnostics to a separate reference."""

import json
from pathlib import Path
import re
import sys


MAX_BYTES = 262144
MAX_REFERENCE = 32768
MAX_TURNS = 8192
REFERENCE = Path(__file__).with_name("replay-reference.json")
IDENTITY = {"source", "engine_revision", "mods", "replay_sha256"}
HASH = r"[0-9a-f]{32}"
OK = re.compile(rf"hash ok \(({HASH})\)")
MISMATCH = re.compile(rf"hash MISMATCH \(({HASH}) != ({HASH})\)")
FINAL = re.compile(rf"# Final state: ({HASH})")


def unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def decode(raw, limit):
    if len(raw) > limit:
        raise ValueError("oversize record")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)


def matches(pattern, value):
    return isinstance(value, str) and re.fullmatch(pattern, value) is not None


def valid_reference(ref):
    fields = IDENTITY | {"last_turn", "turn_length", "checkpoints", "final"}
    if not isinstance(ref, dict) or ref.keys() != fields:
        return False
    mods = ref["mods"]
    last = ref["last_turn"]
    length = ref["turn_length"]
    rows = ref["checkpoints"]
    if (ref["source"] not in ("synthetic", "recorded")
            or not matches(r"[A-Za-z0-9._-]{1,80}", ref["engine_revision"])
            or not matches(r"[0-9a-f]{64}", ref["replay_sha256"])
            or not isinstance(mods, list) or not mods
            or not all(matches(r"[A-Za-z0-9._-]+@[A-Za-z0-9._+-]+", mod) for mod in mods)
            or len({mod.split("@")[0] for mod in mods}) != len(mods)
            or type(last) is not int or not 0 <= last < MAX_TURNS
            or type(length) is not int or not 0 < length < 2**32
            or not isinstance(rows, list) or not rows or not matches(HASH, ref["final"])):
        return False
    previous = -1
    for row in rows:
        if (not isinstance(row, list) or len(row) != 2 or type(row[0]) is not int
                or not previous < row[0] <= last or not matches(HASH, row[1])):
            return False
        previous = row[0]
    return True


def report(status, correct, **details):
    return dict(schema="sloprove-bench-v1", workload="0ad-replay-v1",
                variant="reference", status=status, correct=correct, metrics={},
                boundary="offline nonvisual replay diagnostics", **details)


def check(raw, *, reference=None):
    """The caller controls the frozen reference bytes independently of stdin."""
    try:
        doc = decode(raw, MAX_BYTES)
    except (ValueError, RecursionError):
        return report("failed", None, reason="invalid or oversized input")
    if doc == {"source": "unavailable"}:
        return report("skipped", None, reason="no engine run")
    if not isinstance(doc, dict) or doc.keys() != IDENTITY | {"exit_code", "diagnostics"}:
        return report("failed", None, reason="invalid record")
    try:
        if reference is None:
            with REFERENCE.open("rb") as stream:
                reference = stream.read(MAX_REFERENCE + 1)
        ref = decode(reference, MAX_REFERENCE)
    except (OSError, ValueError, RecursionError):
        return report("failed", None, reason="unreadable reference")
    if not valid_reference(ref):
        return report("failed", None, reason="invalid reference")
    if any(doc[key] != ref[key] for key in IDENTITY):
        return report("failed", None, reason="different replay or configuration")
    if type(doc["exit_code"]) is not int or doc["exit_code"] != 0:
        return report("failed", None, reason="unsuccessful engine exit")

    # Every turn has a marker. Only the frozen subset has a full diagnostic.
    expected = dict(ref["checkpoints"])
    lines = doc["diagnostics"]
    turns = ref["last_turn"] + 1
    if (not isinstance(lines, list) or len(lines) != turns + len(expected) + 1
            or not all(isinstance(line, str) for line in lines)):
        return report("failed", None, reason="invalid diagnostic sequence")
    events = iter(lines)
    first = None
    for turn in range(turns):
        if next(events) != f"Turn {turn} ({ref['turn_length']})...":
            return report("failed", None, reason="unexpected turn marker", turn=turn)
        if turn not in expected:
            continue
        line = next(events)
        match = OK.fullmatch(line)
        if not match:
            match = MISMATCH.fullmatch(line)
            # Engine order is computed hash, then the replay's recorded hash.
            if not match or match[2] != expected[turn] or match[1] == match[2]:
                return report("failed", None, reason="invalid full hash diagnostic", turn=turn)
        if match[1] != expected[turn] and first is None:
            first = turn

    # Missing or malformed evidence anywhere takes precedence over disagreement.
    final = FINAL.fullmatch(next(events))
    if not final:
        return report("failed", None, reason="invalid final state")
    if first is not None:
        return report("failed", False, reason="full hash mismatch", turn=first)
    if final[1] != ref["final"]:
        return report("failed", False, reason="final hash mismatch")
    return report("fixture", True, source=ref["source"], engine_revision=ref["engine_revision"],
                  mods=ref["mods"], replay_sha256=ref["replay_sha256"],
                  full_hash_turns=list(expected), last_turn=ref["last_turn"], final=final[1])


def main():
    if len(sys.argv) != 1:
        print("Expected one JSON record on stdin and no arguments", file=sys.stderr)
        return 2
    result = check(sys.stdin.buffer.read(MAX_BYTES + 1))
    print(json.dumps(result, separators=(",", ":")))
    if result["status"] == "failed":
        return 1 if result["correct"] is False else 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
