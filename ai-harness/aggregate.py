"""Replay the frozen 17-bit supervisor experiment offline. No model or dispatch."""
from hashlib import sha256
import json
import re

from oracle import LANE, check, lean_fixture, oracle
from proposer import deterministic
from smoke import unique


TASK_SHA256 = "42181bd1ee00f4a9e419be309ae86cf723555a049c15c62bc1f0e85895732c5d"
OBSERVATIONS_SHA256 = "0efded6e9a193fd47f553475e06a2f7695dd45a87d6f193a25e6827f8c36a038"
MAX_BYTES = 4096
STARTS = [0, 1, 3, 11, 12]


def load_fixture():
    with (LANE / "aggregate.json").open("rb") as source:
        raw = source.read(MAX_BYTES + 1)
    check(len(raw) <= MAX_BYTES, "oversized fixture")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique)


def inputs(data):
    """Decode only the fixed public task, in its original order."""
    check(set(data) == {"task", "sha256", "observations"}, "unexpected fixture fields")
    task = data["task"]
    check(type(task) is str and sha256(task.encode()).hexdigest() == data["sha256"]
          == TASK_SHA256, "task digest mismatch")
    lines = task.splitlines()
    cases = [(state == "live", int(fuel))
             for state, fuel in re.findall(r"(live|dead) ([0-9]+)", lines[2])]
    stream = json.loads(lines[3].split(": ")[-1])
    pairs = [(int(a), int(b)) for a, b in re.findall(r"\(([0-9]+), ([0-9]+)\)", lines[5])]
    check((len(cases), len(stream), len(pairs)) == (9, 20, 8), "incomplete task")
    return cases, stream, pairs


def window(stream, start):
    check(type(start) is int and 0 <= start <= len(stream) - 8, "invalid Max8 range")
    values = stream[start:start + 8]
    check(all(type(x) is int and -(1 << 31) <= x < (1 << 31) for x in values),
          "invalid signed i32")
    return values


def rightmost(stream, start):
    return max((x, i) for i, x in enumerate(window(stream, start), start))


def reuse(stream, old, new):
    _, winner = rightmost(stream, old)
    window(stream, new)  # Validate the new range. Incoming values do not decide reuse.
    return int(new <= winner < new + 8)


def fixed_reuse(stream, old, new):
    # Independent control. Scan backwards and take the first equal maximum.
    values = window(stream, old)
    window(stream, new)
    index = old + 7 - values[::-1].index(max(values))
    return int(index in range(new, new + 8))


def reference(decisions, cases, stream, pairs):
    verdicts = [decisions[case] for case in cases]
    for (live, fuel), verdict in zip(cases, verdicts):
        expected = "refuse" if fuel < 2 else ("keep" if live else "replace")
        check(verdict == expected, "Lean decision mismatch")
    rv = "".join(str(int(v == "replace")) for v in verdicts)
    cache = "".join(str(reuse(stream, a, b)) for a, b in pairs)
    return rv + cache, verdicts


def parse_reply(reply):
    if type(reply) is not str:
        return None
    bits = reply.strip()
    return bits if re.fullmatch("[01]{17}", bits) else None


def score(reply, expected, verdicts):
    bits = parse_reply(reply)
    if bits is None:
        return None
    hits = [a == b for a, b in zip(bits, expected, strict=True)]
    return {
        "rv_correct": sum(hits[:9]),
        "max8_correct": sum(hits[9:]),
        "direct": sum(hit and v != "refuse" for hit, v in zip(hits[:9], verdicts, strict=True)),
        "false_reuse": sum(not hit and bit == "1" for hit, bit in zip(hits[9:], bits[9:])),
    }


def replay_row(row, expected, verdicts):
    result = score(row["output"], expected, verdicts)
    check(row["valid"] is (result is not None), "format flag mismatch")
    check(result is not None or row["output"] is None, "invalid reply must be null")
    recorded = {k: v for k, v in row.items()
                if k not in ("model", "output", "valid", "seconds", "usage")}
    check(all(type(v) is int for v in recorded.values()) and recorded == (result or {}),
          "recorded counts disagree")
    return {
        "model": row["model"], "valid": row["valid"], "scores": result,
        "correct": None if result is None else row["output"].strip() == expected,
        "supervisor_seconds": row["seconds"], "supervisor_usage": row["usage"],
    }


def replay(data, decisions):
    cases, stream, pairs = inputs(data)
    expected, verdicts = reference(decisions, cases, stream, pairs)
    maxima = [rightmost(stream, i)[0] for i in STARTS]
    check(maxima == [8, 8, 5, 9, 8], "public Max8 mismatch")

    fixed = "".join(str(deterministic(*case)) for case in cases)
    fixed += "".join(str(fixed_reuse(stream, a, b)) for a, b in pairs)
    check(fixed == expected, "fixed control disagrees")
    # Exhaust both proposals per independent decision. No best-of-k model credit.
    hits = sum(bit == target for target in expected for bit in "01")
    check(hits == 17, "enumeration coverage mismatch")

    rows = data["observations"]
    results = [replay_row(row, expected, verdicts) for row in rows]
    # Scores cannot detect changed timings, token charges or equal-score substitutions.
    canonical = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    check(sha256(canonical).hexdigest() == OBSERVATIONS_SHA256, "observations changed")
    return {
        "schema": "sloprove-bench-v1", "workload": "rv64-max8-17-v1",
        "variant": "offline-replay", "status": "fixture", "correct": True, "metrics": {},
        "task_sha256": TASK_SHA256, "reference": expected, "observations": results,
        "deterministic": {"output": fixed, "scores": score(fixed, expected, verdicts)},
        "enumeration": {"bit_attempts": 2 * len(expected), "bit_hits": hits},
        "max8": {
            "schema": "sloprove-bench-v1", "workload": "max8-v1", "variant": "reference",
            "status": "fixture", "correct": True, "metrics": {},
            "starts": STARTS, "maxima": maxima,
        },
    }


def main():
    data = load_fixture()
    with lean_fixture() as lean:
        decisions, _ = oracle(lean)
    print(json.dumps(replay(data, decisions), sort_keys=True))


if __name__ == "__main__":
    main()
