"""Compare paired, offline RV64 threshold observations with local Lean emission."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


FORMAT = "rv64-threshold-v1"
INPUTS = (-2147483648, -1, 6, 7, 8, 2147483647)
MAX_BYTES = 256 * 1024
MAX_CALLS = 512


def require(ok, message):
    if not ok:
        raise ValueError(message)


def decode(code):
    """Read RV64I fields independently of the byte patterns in RV64.step."""
    require(len(code) in (4, 8), "block length")
    word = int.from_bytes(code[:4], "little")
    fields = (word & 127, word >> 7 & 31, word >> 12 & 7, word >> 15 & 31)
    cut = (word >> 20) - ((word >> 31) << 12)
    if len(code) == 8:
        require(fields == (0x13, 11, 0, 0), "expected ADDI a1,zero,k")
        w = int.from_bytes(code[4:], "little")
        slt = (w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25)
        require(slt == (0x33, 10, 2, 10, 11, 0), "expected SLT a0,a0,a1")
    else:
        require(fields == (0x13, 10, 2, 10), "expected SLTI a0,a0,k")
    require(cut == 7, "stale threshold")
    return cut


def completion(code, x, scratch):
    cut = decode(code)
    # Python signed i32 x already denotes the sign-extended RV64 value.
    if len(code) == 8:
        scratch = cut
    return [code.hex(), len(code) // 4, int(x < cut), scratch]


def lean_blocks(*, predicate=None):
    root = Path(__file__).resolve().parents[2]
    args = [] if predicate is None else [predicate]
    run = subprocess.run(
        ["lean", "-DwarningAsError=true", "--run", "cybersprite/rv64/Threshold.lean", *args],
        cwd=root, env=dict(os.environ, LEAN_PATH=".lake/build/lib/lean"),
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, timeout=30, check=True)
    src, dst, rows = json.loads(run.stdout)
    pair, single = bytes(src), bytes(dst)
    require(len(pair) == 8 and len(single) == 4, "Lean block sizes")
    expected = [[x, int(x < 7), *completion(pair, x, 100)[2:],
                 *completion(single, x, 100)[2:]] for x in INPUTS]
    require(rows == expected, "Lean VM or RV64 register mismatch")
    return pair, single


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def parse(raw):
    require(len(raw) <= MAX_BYTES, "trace exceeds 256 KiB")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique)


def fields(obj, names):
    require(type(obj) is dict and obj.keys() == set(names.split()), "unexpected fields")


def integer(n, low, high):
    return type(n) is int and low <= n <= high


def expect(value, expected, name):
    # bool and float must never stand in for an integer register or charge.
    require(type(value) is type(expected), name)
    if isinstance(expected, list):
        require(len(value) == len(expected), name)
        for a, b in zip(value, expected):
            expect(a, b, name)
    else:
        require(value == expected, name)


def check_call(row, index, blocks, baseline, slot):
    fields(row, "id in offer veto hit done commit")
    expect(row["id"], index, "invocation id")
    args = row["in"]
    require(type(args) is list and len(args) == 5, "input shape")
    x, scratch, live, fuel, reserve = args
    require(integer(x, -(1 << 31), (1 << 31) - 1) and
            integer(scratch, 0, (1 << 64) - 1), "register input")
    require(type(live) is bool and integer(fuel, 0, 2) and
            integer(reserve, 0, 3), "policy or budget")
    pair, single = blocks
    offer, veto = row["offer"], row["veto"]
    require(offer is None or (type(offer) is str and len(offer) <= 16), "offer size")
    require(type(veto) is bool, "veto")
    require(not baseline or offer is None, "baseline proposal")

    # RV fuel applies to one block. Reserve covers the entire attempted path.
    admitted = fuel == 2 and reserve >= 2
    replace = admitted and not live and reserve == 3 and offer == single.hex()
    require(not veto or replace, "veto without trial")
    key = (args, offer)
    expect(row["hit"], replace and slot == key, "reuse")
    done = []
    if replace:
        done.append(completion(single, x, scratch))
    if admitted and (not replace or veto):
        done.append(completion(pair, x, scratch))
    expect(row["done"], done, "completed blocks")
    # A committed effect identifies its producer even when both a0 values agree.
    commit = [[done[-1][0], *done[-1][2:]]] if done else []
    expect(row["commit"], commit, "committed effects")
    return key if replace and not veto else None


def check_cost(cost, baseline, body):
    fields(cost, "image peak_ram pair single total dispatch check recovery reuse other")
    for k, n in cost.items():
        if k == "single" and baseline and n is None:
            continue
        require(integer(n, 0, (1 << 64) - 1), "cost " + k)
    pair, single, image = cost["pair"], cost["single"], cost["image"]
    require(pair % 4 == 0 and pair + 8 <= image <= cost["peak_ram"], "pair layout or RAM")
    if single is not None:
        require(single % 4 == 0 and single + 4 <= image and
                (single + 4 <= pair or pair + 8 <= single), "single layout")
    overhead = sum(cost[k] for k in ("dispatch", "check", "recovery", "reuse", "other"))
    require(body + overhead == cost["total"], "instruction total")


def compare(doc, blocks):
    fields(doc, "format source base trial")
    require(doc["format"] == FORMAT and doc["source"] == blocks[0].hex(), "format or source")
    paths = [doc["base"], doc["trial"]]
    for path in paths:
        fields(path, "calls cost")
        require(type(path["calls"]) is list and 1 <= len(path["calls"]) <= MAX_CALLS,
                "call count")
    base, trial = (p["calls"] for p in paths)
    require(len(base) == len(trial), "different call counts")
    slot = None
    totals = [0, 0]
    for i, (a, b) in enumerate(zip(base, trial)):
        try:
            check_call(a, i, blocks, True, None)
            slot = check_call(b, i, blocks, False, slot)
            expect(b["in"], a["in"], "different inputs")
        except ValueError as exc:
            raise ValueError(f"call {i} {exc}") from exc
        for j, row in enumerate((a, b)):
            totals[j] += sum(entry[1] for entry in row["done"])
    before, after = (p["cost"] for p in paths)
    require((before is None) == (after is None), "need both cost records")
    savings = None
    if before is not None:
        check_cost(before, True, totals[0])
        check_cost(after, False, totals[1])
        savings = {k: before[k] - after[k] for k in ("total", "image", "peak_ram")}
    return dict(calls=len(base), commits=sum(len(r["commit"]) for r in trial),
                hits=sum(r["hit"] for r in trial), rollbacks=sum(r["veto"] for r in trial),
                body_instructions=totals, overhead_at_break_even=totals[0] - totals[1],
                reported_savings=savings)


def sample(blocks):
    pair, single = blocks
    base, trial = [], []
    for i, x in enumerate((*INPUTS, 2147483647, 2147483647)):
        ref, opt = completion(pair, x, 100), completion(single, x, 100)
        base.append({"id": i, "in": [x, 100, False, 2, 3], "offer": None, "veto": False,
                     "hit": False, "done": [ref], "commit": [[pair.hex(), *ref[2:]]]})
        veto = i == 7
        last = ref if veto else opt
        trial.append({"id": i, "in": [x, 100, False, 2, 3], "offer": single.hex(),
                      "hit": i >= 6, "veto": veto, "done": [opt, ref.copy()] if veto else [opt],
                      "commit": [[last[0], *last[2:]]]})
    return dict(format=FORMAT, source=pair.hex(), base=dict(calls=base, cost=None),
                trial=dict(calls=trial, cost=None))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true", help="emit a synthetic trace")
    args = parser.parse_args()
    try:
        doc = None if args.sample else parse(sys.stdin.buffer.read(MAX_BYTES + 1))
        blocks = lean_blocks()
        if args.sample:
            doc = sample(blocks)
        report = compare(doc, blocks)
        print(json.dumps(doc if args.sample else report, separators=(",", ":")))
    except (ValueError, RecursionError, OSError, subprocess.SubprocessError) as exc:
        print(f"rv64 comparison failed: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
