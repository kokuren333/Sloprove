"""Check all eight-bit cache proposals on the pinned aggregate fixture offline."""
import json
import re

import aggregate
from oracle import check, lean_fixture, oracle


def scan(stream, start):
    """Left-to-right reduction, replacing on equality."""
    values = aggregate.window(stream, start)
    best = values[0], start
    for i, x in enumerate(values[1:], start + 1):
        if x >= best[0]:
            best = x, i
    return best


def transition(stream, old, new, request):
    """One independent pair. No cache state crosses a pair boundary."""
    cached = scan(stream, old)
    aggregate.window(stream, new)
    if not request:
        return scan(stream, new), "scan", 0
    if not new <= cached[1] < new + 8:
        return scan(stream, new), "recover", 0

    best = cached
    incoming = 0
    for index in range(new, new + 8):
        if not old <= index < old + 8:
            incoming += 1
            best = max(best, (stream[index], index))
    return best, "reuse", incoming


def events(actions, incoming, *, cache=True, hints=True):
    """Unit weights for logical operations, including all eight old windows."""
    scans = len(actions) - actions.count("reuse")
    requests = len(actions) - actions.count("scan")
    counts = {
        "old_reads": 8 * len(actions), "old_comparisons": 7 * len(actions),
        "cache_stores": len(actions) if cache else 0,
        "hint_reads": len(actions) if hints else 0,
        "cache_lookups": requests, "survival_tests": requests,
        "expirations": actions.count("recover"),
        "rescan_reads": 8 * scans, "rescan_comparisons": 7 * scans,
        "incoming_reads": incoming, "incoming_comparisons": incoming,
    }
    return dict(counts, total=sum(counts.values()))


def check_plan(stream, pairs, bits, eligibility, expected):
    check(type(bits) is str and re.fullmatch("[01]{8}", bits), "invalid Max8 plan")
    check(len(pairs) == 8, "invalid pair count")
    actions = []
    incoming = missed = 0
    for (old, new), bit, allowed, target in zip(pairs, bits, eligibility, expected, strict=True):
        winner, action, reads = transition(stream, old, new, bit == "1")
        required = "scan" if bit == "0" else ("reuse" if allowed == "1" else "recover")
        check(action == required, "incorrect reuse guard")
        check(winner == target, "Max8 value or rightmost index mismatch")
        check(reads == (abs(new - old) if action == "reuse" else 0), "incoming count")
        actions.append(action)
        incoming += reads
        missed += bit == "0" and allowed == "1"
    unsafe = actions.count("recover")
    return {
        "actions": actions, "safe": unsafe == 0, "unsafe_requests": unsafe,
        "missed_reuse": missed, "reused": actions.count("reuse"),
        "modeled_events": events(actions, incoming),
    }


def replay(data, decisions):
    # Preserve every score and charge, including malformed and repeated replies.
    original = aggregate.replay(data, decisions)
    _, stream, pairs = aggregate.inputs(data)
    eligibility = "".join(str(aggregate.fixed_reuse(stream, a, b)) for a, b in pairs)
    check(eligibility == original["reference"][9:] == "10011010", "eligibility mismatch")
    expected = [aggregate.rightmost(stream, new) for _, new in pairs]

    # The complete table doubles as the deduplication index for both controls
    # and all well-formed suffixes. A null reply never selects a plan.
    table = {}
    for n in range(256):
        bits = format(n, "08b")
        table[bits] = check_plan(stream, pairs, bits, eligibility, expected)
    safe = [bits for bits, row in table.items() if row["safe"]]
    check(len(safe) == 16, "unexpected safe plan count")
    scan_all = table["00000000"]
    guard_all = table["11111111"]
    fixed = {
        "full_scan": events(scan_all["actions"], 0, cache=False, hints=False),
        "guarded": events(guard_all["actions"], guard_all["modeled_events"]["incoming_reads"],
                          hints=False),
    }
    best = min(fixed, key=lambda name: fixed[name]["total"])
    cheapest = min(safe, key=lambda bits: table[bits]["modeled_events"]["total"])
    proposals = {}
    for row, observation in zip(data["observations"], original["observations"], strict=True):
        reply = aggregate.parse_reply(row["output"])
        if reply is None:
            observation["plan"] = None
            continue
        bits = observation["plan"] = reply[9:]
        result = proposals[bits] = table[bits]
        scores = observation["scores"]
        check(result["unsafe_requests"] == scores["false_reuse"] and
              result["missed_reuse"] + result["unsafe_requests"] == 8 - scores["max8_correct"],
              "plan disagrees with original prediction scores")
    return {
        "schema": "sloprove-bench-v1", "workload": "max8-v1", "variant": "guarded-plan-replay",
        "status": "fixture", "correct": True, "metrics": {}, "comparable": False,
        "starts": original["max8"]["starts"], "maxima": original["max8"]["maxima"],
        "aggregate": original, "pairs": pairs, "eligibility": eligibility,
        "new_maxima": [value for value, _ in expected], "new_rightmost": [i for _, i in expected],
        "fixed_modeled_events": fixed, "best_fixed": best,
        "proposals": proposals, "unique_safe_proposals": sum(p["safe"] for p in proposals.values()),
        "enumeration": {
            "plans": len(table), "safe_plans": len(safe), "checked_pairs": len(table) * len(pairs),
            "recoveries": sum(p["unsafe_requests"] for p in table.values()),
            "modeled_events": sum(p["modeled_events"]["total"] for p in table.values()),
            "cheapest_safe_plan": cheapest, "cheapest_safe_events": table[cheapest]["modeled_events"],
        },
    }


def main():
    data = aggregate.load_fixture()
    with lean_fixture() as lean:
        decisions, _ = oracle(lean)
    print(json.dumps(replay(data, decisions), sort_keys=True))


if __name__ == "__main__":
    main()
