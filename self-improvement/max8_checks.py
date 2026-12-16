"""Regression checks for the host-only selector experiment."""
from itertools import product
import json
from unittest.mock import patch

import max8
import max8_bench as bench
from max8_spec import EXPECTED, FIXTURE, MAX_I32, MIN_I32


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def check_rows():
    xs, starts = FIXTURE
    extremes = (MAX_I32, MAX_I32) + (MIN_I32,) * 8
    for policy in (*max8.FIXED, *max8.THRESHOLDS):
        for row, offsets, expected in (
                (xs, starts, EXPECTED),
                (extremes, (0, 1, 2, 2, 0), (MAX_I32, MAX_I32, MIN_I32, MIN_I32, MAX_I32)),
                (tuple(range(17, 0, -1)), tuple(range(10)), tuple(range(17, 7, -1)))):
            run = max8.checked(row, offsets, policy)
            require(not run.rolled_back and run.outputs == expected, "max8 output")
            require(run.events["push"] == run.events["pop"] + run.events["discard"],
                    "max8 leaked queue entries")
        prefix = tuple(range(18))
        shared = tuple(range(25))
        short = max8.checked(shared, prefix, policy)
        for suffix, last in (((1,) * 8, 18), ((-1,) * 8, 25)):
            longer = max8.checked(shared + suffix, prefix + (last,), policy)
            require(short.decisions == longer.decisions[:-1] and
                    short.outputs == longer.outputs[:-1], "future-dependent selector")
    # Move the oldest maximum out, with and without later equal maxima.
    for row in product((-1, 1), repeat=10):
        result = max8.checked(row, (0, 1, 2), "deque")
        require(result.outputs == tuple(1 if 1 in row[i:i+8] else -1 for i in range(3)),
                "max8 binary sweep")
    with patch.object(max8, "_attempt", side_effect=RuntimeError("ran invalid row")):
        for row, offsets, policy in (
                (xs, (0, -1), 1), (xs, (0, 13), 2), (xs, (True,), 1), (xs, (0.0,), 2),
                (xs, (), 1), (xs, (0,) * 1026, 2), (xs[:7], (0,), 1),
                ((0,) * 8201, (0,), 1), (xs + (MIN_I32 - 1,), starts, 1),
                (xs + (MAX_I32 + 1,), starts, 2), (xs + (False,), starts, 1),
                (xs, starts, True), (xs, starts, 3), (xs, starts, 2.0)):
            try:
                max8.checked(row, offsets, policy)
            except ValueError:
                continue
            raise RuntimeError("invalid max8 row or rule accepted")


def recovery():
    original = max8._attempt

    def reorder(xs, starts, policy, events):
        values, decisions = original(xs, starts, policy, events)
        return values[::-1], decisions

    def corrupt_proposal(xs, starts, policy, events):
        if policy == 2:
            return reorder(xs, starts, policy, events)
        return original(xs, starts, policy, events)

    fixed = max8.checked(*FIXTURE, "scan")
    clean = max8.checked(*FIXTURE, 2)
    with patch.object(max8, "_attempt", corrupt_proposal):
        retry = max8.checked(*FIXTURE, 2)
        require(retry.rolled_back and retry.outputs == EXPECTED and
                retry.decisions == fixed.decisions and retry.events["rollback"] == 1 and
                retry.events["check"] == 12 and retry.events["publish"] == 5 and
                retry.cost > clean.cost, "max8 failed rollback accounting")
        winner, training = bench.synthesize()
        require(winner != 2 and training["thresholds"][1]["rejected"] and
                training["cost"] > 217394, "failed max8 attempt omitted or accepted")
    with patch.object(max8, "_attempt", reorder):
        try:
            max8.checked(*FIXTURE, 2)
        except RuntimeError as err:
            require(str(err) == "max8 rollback mismatch", "unexpected rollback error")
        else:
            raise RuntimeError("bad max8 retry published")
    require(max8.checked(*FIXTURE, "scan") == fixed, "max8 baseline changed")


def smoke():
    check_rows()
    recovery()
    report = json.loads(json.dumps(bench.report(), sort_keys=True))
    require(report["schema"] == "sloprove-bench-v1" and report["status"] == "fixture"
            and report["workload"] == "max8-v1" and report["correct"], "max8 report")
    m = report["metrics"]
    runs = m["held_out"]["runs"]
    require(m["frozen_threshold"] == 2 and m["training"]["cost"] == 217394
            and m["training"]["checking_included"] == 97300, "max8 training changed")
    require(m["held_out"]["best_fixed"] == "scan" and
            [runs[p]["cost"] for p in (*max8.FIXED, "before", "after")]
            == [270684, 327137, 295902, 283425], "max8 panel cost")
    for name, expected in (("before", 1171), ("after", 147)):
        run = runs[name]
        require(not run["rejected"] and run["events"]["switch"] == expected and
                run["cost"] == sum(r["cost"] for r in run["traces"].values()) and
                run["regret"] == run["cost"] - runs["scan"]["cost"], "max8 regret")
    require(runs["after"]["traces"]["stride1"]["regret"] == 3092 and
            runs["after"]["traces"]["alternating"]["switches"] == 0 and
            runs["before"]["traces"]["alternating"]["switches"] == 1024,
            "max8 trace comparisons")
    require(m["decision"] == "reject cost" and m["retained"] == "scan"
            and m["end_to_end"] == 1394542 and m["vs_best_fixed"]["panels_to_strict_gain"] is None
            and m["vs_before"]["panels_to_strict_gain"] == 90
            and bench.economics(12, 5, 9)["panels_to_strict_gain"] == 4,
            "max8 break-even or retention")
    print("max8 fixture", list(EXPECTED), "modeled events", m["end_to_end"],
          "best fixed scan", runs["scan"]["cost"], m["decision"])
