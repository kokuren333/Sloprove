"""Regression checks for the host-only selector experiment."""
from dataclasses import replace
from itertools import pairwise, product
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


def cache_rows():
    for xs in product((-1, 1), repeat=10):
        result = max8.checked(xs, (0, 1, 2), "cache")
        expected = tuple(1 if 1 in xs[i:i+8] else -1 for i in range(3))
        # Exactly the outgoing unique maximum forces a rescan, even if
        # the incoming element turns out to have that same value.
        expired = sum(xs[i] > max(xs[i+1:i+8]) for i in (0, 1))
        require(result.outputs == expected and result.events["expired"] == expired
                and result.events["seed"] == 1 + expired, "cached binary sweep")

    starts = tuple(range(10))
    for xs, cost, seeds, writes in ((tuple(range(17, 0, -1)), 469, 10, 10),
                                    ((MAX_I32,) * 17, 325, 1, 10)):
        result = max8.checked(xs, starts, "cache")
        require(result.events["seed"] == result.events["discard"] == seeds
                and result.events["cache_write"] == writes and result.cost == cost
                and bench.cache_balance(result.events)["delta_vs_scan"]
                == cost - max8.checked(xs, starts, "scan").cost, "cache lifetime")

    # Cold entry and three gaps cost 27. The winner at 31 survives
    # each following step without another write.
    xs = (0,) * 31 + (1,) + (0,) * 4
    offsets = (0, 8, 16, 24, 25, 26, 27, 28)
    for n, delta in ((6, 9), (7, 0), (8, -9)):
        run = max8.checked(xs, offsets[:n], "cache")
        balance = bench.cache_balance(run.events)
        require(balance["reuses_for_strict_gain_at_same_overhead"] == 4 and
                balance["delta_vs_scan"] == delta ==
                run.cost - max8.checked(xs, offsets[:n], "scan").cost, "strict cache gain")

    xs = (MAX_I32, MAX_I32) + (MIN_I32,) * 23
    for policy in ("cache", *max8.CACHE_RULES):
        run = max8.checked(xs, (0, 1, 2, 2, 0, 8), policy)
        require(not run.rolled_back and run.outputs == (
            MAX_I32, MAX_I32, MIN_I32, MIN_I32, MAX_I32, MIN_I32), "cache extremes")
        prefix = tuple(range(18))
        initial = max8.checked(xs, prefix, policy)
        k = max8.CACHE_RULES.get(policy, 0)
        require(initial.decisions == ("scan",) * k + ("cache",) * (18-k),
                "wrong cache entry")
        for tail, last in ((MAX_I32, 18), (MIN_I32, 25)):
            longer = max8.checked(xs + (tail,) * 8, prefix + (last,), policy)
            require(initial.decisions == longer.decisions[:-1] and
                    initial.outputs == longer.outputs[:-1], "cache lookahead")
            if last == 25:
                require(longer.events["invalidate"] == 1 and
                        longer.events["switch"] == (2 if k else 0) and
                        longer.events["fallback"] == int(bool(k)), "cache gap")
    with patch.object(max8, "_attempt", side_effect=RuntimeError("ran invalid cache row")):
        for policy, offsets in (("cache", (0, -1)), ("cache-2", (0, 18)),
                                ("cache-3", (0,)), ("cache-01", (0,))):
            try:
                max8.checked(xs, offsets, policy)
            except ValueError:
                continue
            raise RuntimeError("invalid cache input accepted")


def cache_experiment():
    pilot = bench.CACHED
    report = json.loads(json.dumps(bench.report(pilot)))
    require(report["correct"] and report["status"] == "fixture" and
            len(report["fixture_outputs"]) == 13 and
            all(tuple(v) == EXPECTED for v in report["fixture_outputs"].values()),
            "cached fixture")
    require({s for _, s, _ in pilot.held}.isdisjoint(
        s for _, s, _ in (*bench.TRAIN, *bench.HELD)), "reused panel seeds")
    m = report["metrics"]
    training = m["training"]
    require(len(training["thresholds"]) == 10 and training["cost"] == 397712 and
            training["checking_included"] == 180700 and training["generation_and_ranking"] == 20
            and m["checking_included"] == 842020, "expanded search accounting")
    for panel in (training["initial"], m["held_out"]):
        runs = panel["runs"]
        for name, trace in runs["cache"]["traces"].items():
            require(trace["balance"]["delta_vs_scan"] ==
                    trace["cost"] - runs["scan"]["traces"][name]["cost"], "cache break-even")
            best = min(runs[p]["traces"][name]["cost"] for p in pilot.fixed)
            for run in runs.values():
                row = run["traces"][name]
                require(row["regret"] == row["cost"] - best, "cache trace regret")
    runs = m["held_out"]["runs"]
    require(m["frozen_strategy"] == "cache" and m["frozen_threshold"] == 2 and
            runs["before"]["policy"] == 2 and runs["after"]["policy"] == "cache-2" and
            [runs[p]["cost"] for p in (*pilot.fixed, "before", "after")] ==
            [270684, 327022, 271378, 283417, 280941], "cache panel cost")
    balance = m["fixed_cache_balance"]
    require(balance["delta_vs_scan"] == 694 and balance["reuses"] == 2689 and
            balance["reuses_for_strict_gain_at_same_overhead"] == 2767 and
            m["held_out"]["best_fixed"] == "scan" and runs["after"]["regret"] == 10257 and
            runs["after"]["events"]["switch"] == 147 and m["end_to_end"] == 1831154 and
            m["vs_before"]["panels_to_strict_gain"] == 627 and
            m["vs_best_fixed"]["panels_to_strict_gain"] is None and
            m["decision"] == "reject cost" and m["retained"] == "scan", "cache economics")

    original = max8._attempt

    def corrupt(xs, starts, policy, events):
        values, decisions = original(xs, starts, policy, events)
        if policy == "cache-2" and len(starts) == steps + 1:
            return values[::-1], decisions
        return values, decisions

    with patch.object(max8, "_attempt", corrupt):
        steps = bench.TRAIN_STEPS
        winner, failed = bench.synthesize(pilot)
        require(winner != "cache-2" and failed["cost"] > training["cost"] and
                any(t["policy"] == "cache-2" and t["rejected"] for t in failed["thresholds"]),
                "failed cache training")
        steps = bench.HELD_STEPS
        rejected = bench.report(pilot)
        bad = rejected["metrics"]
        events = bad["held_out"]["runs"]["after"]["events"]
        require(not rejected["correct"] and bad["decision"] == "reject mismatch" and
                bad["retained"] == "scan" and bad["vs_best_fixed"] is None and
                bad["end_to_end"] > m["end_to_end"] and events["rollback"] == 6 and
                events["publish"] == 6150 and events["check"] == 12312, "cache rollback")
    print("max8 cache", balance["reuses"], "reuses, regret", runs["after"]["regret"],
          "modeled events", m["end_to_end"], m["decision"])


def holdout_partition():
    pilot = bench.HOLDOUT
    first, *rest = pilot.held
    # The first case reuses training with a fresh name and seed. Also
    # try a split run, a rotation from the old panel and a within-panel copy.
    bad_rows = (
        ("new", 50, bench.TRAIN[3][2]),
        ("split", 50, ((1, 2), (1, 2), (8, 4)) * 2),
        ("rotated", 50, ((8, 64), (1, 64))),
        ("copy", 50, rest[0][2]),
        (first[0], 11, first[2]),
        (first[0], 31, first[2]),
        (first[0], rest[0][1], first[2]),
        (rest[0][0], first[1], first[2]),
        ("incomplete", 50, ((1, 2), (8, 1))),
    )
    bad_panels = [tuple(rest)] + [(row, *rest) for row in bad_rows]
    with patch.object(bench, "synthesize", side_effect=RuntimeError("trained on invalid split")):
        for held in bad_panels:
            try:
                bench.experiment(replace(pilot, held=held))
            except ValueError:
                continue
            raise RuntimeError("invalid max8 partition accepted")


def holdout_experiment():
    pilot = bench.HOLDOUT
    report = json.loads(json.dumps(bench.report(pilot)))
    m = report["metrics"]
    runs = m["held_out"]["runs"]
    require(report["correct"] and report["status"] == "fixture" and
            report["variant"] == "causal-cache-holdout-v1" and
            len(report["inputs"]["partition"]["excluded_prior_panels"]) == 2 and
            (runs["after"]["policy"], m["training"]) == bench.synthesize(bench.CACHED)
            and runs["before"]["policy"] == 2 and runs["after"]["policy"] == "cache-2",
            "holdout changed training or frozen rules")
    rows = bench.panel(pilot.held, bench.HELD_STEPS)
    prior = bench.panel((*bench.TRAIN, *bench.CACHED.held), bench.HELD_STEPS)
    schedules = {starts for _, starts in rows.values()}
    require(len(schedules) == 6 and schedules.isdisjoint(starts for _, starts in prior.values())
            and sum(b - a == 1 for starts in schedules for a, b in pairwise(starts)) == 3072,
            "holdout overlap or stride mix")
    for name, (xs, starts) in rows.items():
        expected = tuple(max(xs[i:i+8]) for i in starts)
        best = min(runs[p]["traces"][name]["cost"] for p in pilot.fixed)
        for run in runs.values():
            result = max8.checked(xs, starts, run["policy"])
            trace = run["traces"][name]
            switches = sum(a != b for a, b in pairwise(result.decisions))
            require(not result.rolled_back and result.outputs == expected and
                    trace["cost"] == result.cost and trace["regret"] == result.cost - best
                    and trace["switches"] == switches, "holdout ordered replay or regret")
    require([runs[p]["cost"] for p in (*pilot.fixed, "before", "after")] ==
            [270684, 327030, 271606, 295879, 287886] and
            m["held_out"]["best_fixed"] == "scan" and runs["after"]["regret"] == 17202
            and runs["after"]["events"]["switch"] == 813
            and runs["after"]["events"]["fallback"] == runs["after"]["events"]["invalidate"] == 405,
            "holdout costs or switching")
    require(m["checking_included"] == 842020 and m["held_out_control_cost"] == 1165199
            and m["end_to_end"] == 1850797 and m["vs_before"]["panels_to_strict_gain"] == 196
            and m["vs_best_fixed"]["panels_to_strict_gain"] is None
            and m["decision"] == "reject cost" and m["retained"] == "scan", "holdout economics")

    # A single bad final value must charge a complete retry of exactly one row.
    original = max8._attempt
    faulty = rows["bursts"]

    def corrupt(xs, starts, policy, events):
        values, decisions = original(xs, starts, policy, events)
        if policy == "cache-2" and (xs, starts) == faulty:
            values = (*values[:-1], values[-1] ^ 1)
        return values, decisions

    with patch.object(max8, "_attempt", corrupt):
        rejected = bench.report(pilot)
    bad = rejected["metrics"]
    after = bad["held_out"]["runs"]["after"]
    events = after["events"]
    require(not rejected["correct"] and after["rejected"] == ["bursts"]
            and bad["decision"] == "reject mismatch" and bad["retained"] == "scan"
            and bad["vs_best_fixed"] is None and bad["vs_before"] is None
            and bad["end_to_end"] - m["end_to_end"] == 17431 and events["rollback"] == 1
            and events["switch"] == 814 and events["publish"] == 6150 and events["check"] == 7182,
            "holdout retry or publication")
    print("max8 holdout", len(rows), "disjoint schedules, regret", runs["after"]["regret"],
          "modeled events", m["end_to_end"], m["decision"])


def paired_experiment():
    pilot = bench.PAIRED
    report = json.loads(json.dumps(bench.report(pilot)))
    m = report["metrics"]
    runs = m["diagnostic"]["runs"]
    require(report["variant"] == "causal-cache-paired-v1" and report["status"] == "fixture"
            and report["correct"] and "held_out" not in report["inputs"]
            and report["inputs"]["shared_seed"] == 51 and len(report["fixture_outputs"]) == 13
            and all(tuple(v) == EXPECTED for v in report["fixture_outputs"].values())
            and (runs["after"]["policy"], m["training"]) == bench.synthesize(bench.HOLDOUT)
            and runs["before"]["policy"] == 2 and runs["after"]["policy"] == "cache-2",
            "paired fixture or frozen rules")
    rows = bench.paired_panel(pilot)
    require(len(rows) == 24 and all(set(r["traces"]) == set(rows) for r in runs.values()),
            "incomplete paired panel")
    prior = bench.panel(bench.HOLDOUT.held, bench.HELD_STEPS)
    common = rows["gapHeavy/random"][0]
    for schedule, (_, starts) in prior.items():
        xs = common[:starts[-1] + 8]
        inc = tuple(sorted(xs))
        require(len(set(inc)) == len(xs), "monotone inputs contain ties")
        patterns = {"increasing": inc, "decreasing": inc[::-1], "random": xs,
                    "duplicates": ((MIN_I32, MAX_I32) * (len(xs) // 2 + 1))[:len(xs)]}
        # Two consecutive +1 steps are necessary and sufficient for both rules.
        active = [i >= 2 and s == starts[i-2] + 2 for i, s in enumerate(starts)]
        for pattern, values in patterns.items():
            name = f"{schedule}/{pattern}"
            require(rows[name] == (values, starts), "unpaired values or starts")
            expected = tuple(max(values[s:s+8]) for s in starts)
            best = min(runs[p]["traces"][name]["cost"] for p in pilot.fixed)
            for label, run in runs.items():
                result = max8.checked(values, starts, run["policy"])
                trace = run["traces"][name]
                require(not result.rolled_back and result.outputs == expected
                        and trace["events"] == result.events and trace["cost"] == result.cost
                        and trace["regret"] == result.cost - best
                        and trace["checking_included"] == len(xs) + 17 * len(starts) + 3,
                        "paired output or accounting")
                if label in ("before", "after"):
                    reuse = "deque" if label == "before" else "cache"
                    require(result.decisions == tuple(reuse if a else "scan" for a in active)
                            and trace["switches"] == sum(a != b for a, b in pairwise(active)),
                            "value-dependent decisions")
                if label in ("cache", "after"):
                    # Only a unique departing winner expires. A tied survivor wins.
                    expired = sum(values[s] > max(values[s+1:s+8])
                                  for i, (s, t) in enumerate(pairwise(starts))
                                  if t == s + 1 and (label == "cache" or active[i]))
                    require(trace["expired"] == expired, "incorrect expiration count")
            after = runs["after"]["traces"][name]
            rising = runs["after"]["traces"][f"{schedule}/increasing"]
            balance = after["balance"]
            require(balance["expiration_penalty"] == 16 * after["expired"]
                    and after["cost"] - rising["cost"] ==
                    16 * after["expired"] - balance["writes_avoided"]
                    and balance["delta_vs_scan"] == after["cost"] - runs["scan"]["traces"][name]["cost"],
                    "paired contrast")
    require([runs[p]["cost"] for p in (*pilot.fixed, "before", "after")] ==
            [1082736, 1279143, 1121815, 1176989, 1173441]
            and m["diagnostic"]["best_fixed"] == "scan" and runs["after"]["regret"] == 90705
            and runs["after"]["events"]["switch"] == 3252
            and m["selector_balance"] == {"increasing_vs_scan": 58580, "expiration_penalty": 34608,
                                          "writes_avoided": 2483, "delta_vs_scan": 90705}
            and m["checking_included"] == 2825980 and m["diagnostic_control_cost"] == 4660683
            and m["end_to_end"] == 6231836 and m["vs_before"]["panels_to_strict_gain"] == 1426
            and m["vs_best_fixed"]["panels_to_strict_gain"] is None
            and m["decision"] == "reject cost" and m["retained"] == "scan", "paired economics")
    prior_events = bench.evaluate(prior, "cache-2")["events"]
    require(bench.selector_balance(prior_events) ==
            {"increasing_vs_scan": 14645, "expiration_penalty": 4064,
             "writes_avoided": 1507, "delta_vs_scan": 17202}, "prior loss attribution")
    earlier = bench.panel(bench.CACHED.held, bench.HELD_STEPS)
    earlier_events = bench.evaluate(earlier, "cache-2")["events"]
    require(bench.selector_balance(earlier_events) ==
            {"increasing_vs_scan": 7219, "expiration_penalty": 4912,
             "writes_avoided": 1874, "delta_vs_scan": 10257}, "cache pilot loss attribution")
    # Check both historical schedule sets against one identical increasing stream.
    for historical, expected_delta in ((earlier, 7219), (prior, 14645)):
        rising = {name: (tuple(range(len(xs))), starts)
                  for name, (xs, starts) in historical.items()}
        require(bench.evaluate(rising, "cache-2")["cost"] - bench.evaluate(rising, "scan")["cost"]
                == expected_delta, "increasing schedule control")
    paired_recovery(rows, m["end_to_end"])
    print("max8 paired", len(rows), "cells, regret", runs["after"]["regret"],
          "modeled events", m["end_to_end"], m["decision"])


def paired_recovery(rows, clean_cost):
    for seed in (True, -1, 11, 21, 31, 41, 2**32):
        try:
            bench.paired_panel(replace(bench.PAIRED, paired_seed=seed))
        except ValueError:
            continue
        raise RuntimeError("accepted invalid or reused paired seed")

    original = max8._attempt
    target = "bursts/duplicates"

    def corrupt(xs, starts, policy, events):
        values, decisions = original(xs, starts, policy, events)
        if policy == "cache-2" and (xs, starts) == rows[target]:
            values = (*values[:-1], MIN_I32)
        return values, decisions

    with patch.object(max8, "_attempt", corrupt):
        report = bench.report(bench.PAIRED)
    bad = report["metrics"]
    after = bad["diagnostic"]["runs"]["after"]
    require(not report["correct"] and after["rejected"] == [target]
            and bad["decision"] == "reject mismatch" and bad["retained"] == "scan"
            and bad["vs_best_fixed"] is None and bad["vs_before"] is None
            and "selector_balance" not in bad and bad["end_to_end"] - clean_cost == 17431
            and after["events"]["rollback"] == 1 and after["events"]["publish"] == 24600
            and after["traces"][target]["events"]["check"] == 2052, "paired rollback")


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
    cache_rows()
    cache_experiment()
    holdout_partition()
    holdout_experiment()
    paired_experiment()
