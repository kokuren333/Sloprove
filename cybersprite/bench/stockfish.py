"""Check normalized Stockfish 17.1 perft summaries offline. Never launch an engine."""

import json
import re
import sys


MAX_BYTES = 4096
ENGINE = "Stockfish 17.1"
# sf_17.1 tests/perft.sh, first three standard positions, in release order.
CASES = (
    ("startpos", 7, 3195901860),
    ("fen r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq -", 5, 193690690),
    ("fen 8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - -", 7, 178633661),
)


def unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def report(status, correct, **details):
    return dict(schema="sloprove-bench-v1", workload="stockfish-perft-v1",
                variant="reference", status=status, correct=correct, metrics={},
                boundary="offline summary comparison", **details)


def check(raw):
    if len(raw) > MAX_BYTES:
        return report("failed", None, reason="input exceeds 4096 bytes")
    try:
        doc = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    except (ValueError, RecursionError):
        return report("failed", None, reason="invalid JSON or duplicate key")
    if doc == {"source": "unavailable"}:
        return report("skipped", None, reason="no engine run")

    fields = {"source", "engine", "threads", "chess960", "exit_code", "cases"}
    if (not isinstance(doc, dict) or doc.keys() != fields
            or doc["source"] not in ("synthetic", "recorded")):
        return report("failed", None, reason="invalid record")
    if (doc["engine"] != ENGINE or type(doc["threads"]) is not int
            or doc["threads"] != 1 or doc["chess960"] is not False):
        return report("failed", None, reason="wrong engine or configuration")
    if type(doc["exit_code"]) is not int or doc["exit_code"] != 0:
        return report("failed", None, reason="unsuccessful engine exit")
    cases = doc["cases"]
    if not isinstance(cases, list) or len(cases) != len(CASES):
        return report("failed", None, reason="expected three cases")

    checked = []
    mismatch = None
    for index, (row, (position, depth, expected)) in enumerate(zip(cases, CASES)):
        if (not isinstance(row, dict) or row.keys() != {"position", "depth", "result"}
                or row["position"] != position or type(row["depth"]) is not int
                or row["depth"] != depth or not isinstance(row["result"], str)):
            return report("failed", None, reason="invalid case", index=index)
        match = re.fullmatch(r"Nodes searched: (0|[1-9][0-9]{0,19})", row["result"])
        nodes = int(match[1]) if match else None
        if nodes is None or nodes >= 2**64:
            return report("failed", None, reason="invalid node total", index=index)
        if nodes != expected and mismatch is None:
            mismatch = index
        checked.append(dict(position=position, depth=depth, nodes=nodes))

    # A malformed record cannot establish disagreement with the reference.
    if mismatch is not None:
        return report("failed", False, reason="node mismatch", index=mismatch,
                      source=doc["source"])
    return report("fixture", True, source=doc["source"], engine=ENGINE,
                  threads=1, chess960=False, cases=checked)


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
