"""Offline comparison of the two pinned Zero.check batches. No inference or dispatch."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from time import perf_counter_ns
from typing import NamedTuple

from smoke import unique
from wasm_check import PASS, digest, require
from zero_oracle import decisions


MODELS = ("smol-free", "smol-grammar", "gpt-6-luna", "gpt-6.3-astra")
# SHA256 of each prompt, then of the four NUL-separated JSON files in MODELS order.
PINS = (
    ("4fe347279e292936042f15154339030f7817646671a16cb4ecb8c9ae5a166cde",
     "c7a13db7afd62555b543872bf5364e2dd3a1b1865816c3542d9de8abba174e5a"),
    ("a32690783d1ea2068cccc2f315f6e6b9892127214815d1343cbb9871780cedb3",
     "619c7c90596012dfd54c1b34da888b92e2f372b23aabb987f54621fe3a385bec"),
)
MAX_BYTES = 1024
ROW = re.compile(rb"(?:(?:0|[1-9]|[12][0-9]|3[0-2]) ){4}(?:[01] ){3}[01]\n")


class Batch(NamedTuple):
    data: bytes
    rows: list[tuple[int, ...]]
    expected: str
    records: list[dict]


def read(path):
    with path.open("rb") as stream:
        data = stream.read(MAX_BYTES + 1)
    require(len(data) <= MAX_BYTES, "oversized gate input")
    return data


def parse_cases(data):
    lines = data.splitlines(keepends=True)
    require(len(lines) == 12 and all(map(ROW.fullmatch, lines)), "bad descriptor table")
    rows = [tuple(map(int, line.split())) for line in lines]
    require(all(b and d for a, b, c, d, *_ in rows), "empty write outside replay")
    require(len(set(rows)) == 12, "duplicate descriptor")
    return rows


def refusal(row):
    """Independent interval and evidence checks on parsed, nonempty rows."""
    a, b, c, d, zero, fresh_zero, clean, indexed = row
    if a + b > 16 or c + d > 16:
        return "bounds"
    if max(a, c) < min(a + b, c + d):
        return "overlap"
    if not zero:
        return "payload"
    if not fresh_zero:
        return "fresh_zero"
    if not clean:
        return "host"
    if indexed:
        return "index"
    return None


def batch(directory, pins):
    prompt = read(directory / "prompt.txt")
    data = read(directory / "cases")
    require(digest(prompt) == pins[0] and prompt.endswith(b"\n" + data), "prompt mismatch")
    rows = parse_cases(data)
    expected = "".join("1" if refusal(r) is None else "0" for r in rows)
    ref = json.loads(read(directory / "reference.json").decode(), object_pairs_hook=unique)
    require(ref == {"sha256": pins[0], "gold": expected}, "reference mismatch")
    raw = [read(directory / (name + ".json")) for name in MODELS]
    require(digest(b"\0".join(raw)) == pins[1], "model records mismatch")
    records = [json.loads(item.decode(), object_pairs_hook=unique) for item in raw]
    require([item["name"] for item in records] == list(MODELS), "model order mismatch")
    return Batch(data, rows, expected, records)


def score(record, rows, ids, checked):
    result = {"recorded_seconds": record["seconds"], "usage": record["usage"]}
    if record["valid"] is False:
        require(not {"bits", "correct", "blocked", "missed"}.intersection(record),
                "contradictory malformed record")
        return dict(result, malformed=True, batch_refused=True, scored=0, accepted=0)
    bits = record.get("bits")
    require(record["valid"] is True and type(bits) is str and re.fullmatch("[01]{12}", bits),
            "invalid decision vector")
    blocked = []
    missed = accepted = correct = false_accepts = 0
    for case, row, bit, ok in zip(ids, rows, bits, checked, strict=True):
        reason = refusal(row)
        require(ok == ("1" if reason is None else "0"), "Lean disagreement")
        correct += bit == ok
        missed += bit == "0" and ok == "1"
        if bit == "1":
            false_accepts += reason is not None
            if ok == "1":
                accepted += 1
            else:
                blocked.append({"case": case, "reason": reason})
    for key, count in (("correct", correct), ("missed", missed), ("blocked", len(blocked))):
        require(type(record.get(key)) is int and record[key] == count, "score mismatch")
    return dict(result, malformed=False, batch_refused=False, scored=len(bits),
                correct=correct, proposed_no=bits.count("0"), missed=missed,
                false_accepts=false_accepts, interceptions=blocked, accepted=accepted)


def replay(gate):
    batches = [batch(gate, PINS[0]), batch(gate / "round2", PINS[1])]
    canonical = {row: index for index, row in enumerate(batches[0].rows, 1)}
    require(canonical.keys() == set(batches[1].rows), "unpaired cases")
    start = perf_counter_ns()
    checked = decisions(gate, [b.data for b in batches])
    elapsed = perf_counter_ns() - start
    require(checked == [b.expected for b in batches], "Lean reference mismatch")

    rounds = []
    paired = {name: [] for name in MODELS}
    for item, vector in zip(batches, checked, strict=True):
        ids = [canonical[row] for row in item.rows]
        results = {}
        for rec in item.records:
            name = rec["name"]
            results[name] = score(rec, item.rows, ids, vector)
            if rec["valid"]:
                paired[name].append(dict(zip(ids, rec["bits"], strict=True)))
        rounds.append({"case_order": ids, "checked": vector, "models": results})

    changes = {}
    for name, pairs in paired.items():
        if len(pairs) == 2:
            a, b = pairs
            changes[name] = sorted(k for k in a if a[k] != b[k])
    return {"pass": PASS, "scope": "synthetic descriptor decisions only",
            "distinct_cases": len(canonical), "lean_build_proof_replay_ns": elapsed,
            "rounds": rounds, "changed_cases_when_both_valid": changes}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.parse_args()
    root = Path(os.environ.get("SLOPROVE_WASM_FIXTURES") or
                Path.home() / "slop-astra" / "wasm-pilot")
    try:
        report = replay(root / "gate")
    except (OSError, ValueError, subprocess.SubprocessError, RecursionError):
        parser.exit(2, "refused: check gate inputs and Lean replay\n")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
