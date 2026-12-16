"""Run one offline max8-v1 experiment and emit one fixture report."""
import argparse
from collections import Counter
from dataclasses import dataclass, replace
from itertools import accumulate, cycle, islice
import json
import platform

from max8 import ALL_FIXED, BEFORE, CACHE_RULES, FIXED, THRESHOLDS, checked
from max8_spec import EXPECTED, FIXTURE, MAX_I32, MIN_I32

# Each descriptor gives a name, sample seed and repeated (stride, count) runs.
TRAIN = (("unit", 11, ((1, 1),)), ("gap", 12, ((8, 1),)),
         ("alternate", 13, ((1, 1), (8, 1))), ("short", 14, ((1, 4), (8, 4))),
         ("long", 15, ((1, 16), (8, 16))))
HELD = (("stride1", 21, ((1, 1),)), ("stride8", 22, ((8, 1),)),
        ("alternating", 23, ((1, 1), (8, 1))), ("block8", 24, ((1, 8), (8, 8))),
        ("block64", 25, ((1, 64), (8, 64))), ("block512", 26, ((1, 512), (8, 512))))
TRAIN_STEPS, HELD_STEPS = 128, 1024


@dataclass(frozen=True)
class Pilot:
    variant: str
    fixed: tuple
    rules: tuple  # Prior rule first, then alternatives in tie-break order.
    held: tuple
    disjoint_schedules: bool = False
    paired_seed: int | None = None

    @property
    def scope(self):
        return "diagnostic" if self.paired_seed is not None else "held_out"


ORIGINAL = Pilot("causal-threshold-v1", FIXED, THRESHOLDS, HELD)
# Start from v1's frozen deque threshold. Keep workload shapes, replace samples.
CACHED = Pilot("causal-cache-v2", ALL_FIXED,
               (2, BEFORE, *THRESHOLDS[2:], *CACHE_RULES),
               tuple((name, seed + 10, runs) for name, seed, runs in HELD))
# Preserve the cache search and total stride mix. Change only the six test rows.
HOLDOUT = Pilot("causal-cache-holdout-v1", CACHED.fixed, CACHED.rules, (
    ("adjacentHeavy", 41, ((1, 3), (8, 1))),
    ("gapHeavy", 42, ((1, 1), (8, 3))),
    ("bursts", 43, ((1, 1), (8, 7), (1, 2), (8, 1), (1, 13), (8, 8))),
    ("gapBursts", 44, ((8, 2), (1, 11), (8, 12), (1, 1), (8, 2), (1, 4))),
    ("gapFirst32", 45, ((8, 32), (1, 32))),
    ("gapFirst96And32", 46, ((8, 96), (1, 96), (8, 32), (1, 32))),
), disjoint_schedules=True)
PAIRED = replace(HOLDOUT, variant="causal-cache-paired-v1", paired_seed=51)
PATTERNS = ("increasing", "decreasing", "duplicates", "random")


def strides(runs, transitions):
    pattern = tuple(stride for stride, count in runs for _ in range(count))
    return islice(cycle(pattern), transitions)


def schedule(runs):
    """Expand whole cycles at a common horizon, even for the shorter training rows."""
    if (not runs or any(type(s) is not int or s not in (1, 8) or type(n) is not int or n < 1
                        for s, n in runs)
            or HELD_STEPS % sum(n for _, n in runs)):
        raise ValueError("invalid stride cycle")
    return bytes(strides(runs, HELD_STEPS))


def check_partition(held):
    """Reject duplicates even when runs are split, repeated or cyclically shifted."""
    prior = (*TRAIN, *ORIGINAL.held, *CACHED.held)
    seeds = {seed for _, seed, _ in prior}
    names = set()
    schedules = {schedule(runs) for _, _, runs in prior}
    if len(held) != len(CACHED.held):
        raise ValueError("wrong holdout budget")
    for name, seed, runs in held:
        if name in names or type(seed) is not int or not 0 <= seed < 2**32 or seed in seeds:
            raise ValueError("duplicate name or invalid holdout seed")
        pattern = schedule(runs)
        if any(pattern in previous + previous for previous in schedules):
            raise ValueError("repeated stride schedule")
        names.add(name)
        seeds.add(seed)
        schedules.add(pattern)


def panel(descriptors, transitions):
    rows = {}
    for name, seed, runs in descriptors:
        starts = tuple(accumulate(strides(runs, transitions), initial=0))
        xs = []
        state = seed
        for _ in range(starts[-1] + 8):
            state = (1664525 * state + 1013904223) % 2**32
            xs.append(state - 2**31)
        rows[name] = (tuple(xs), starts)
    return rows


def paired_panel(pilot):
    """Permute a common prefix per span, plus a separate tied-extremes control."""
    seed = pilot.paired_seed
    prior = (*TRAIN, *ORIGINAL.held, *CACHED.held, *pilot.held)
    if type(seed) is not int or not 0 <= seed < 2**32 or any(seed == s for _, s, _ in prior):
        raise ValueError("invalid paired seed")
    descriptors = ((name, seed, runs) for name, _, runs in pilot.held)
    rows = {}
    for name, (xs, starts) in panel(descriptors, HELD_STEPS).items():
        ordered = tuple(sorted(xs))
        duplicates = tuple((MIN_I32, MAX_I32)[i % 2] for i in range(len(xs)))
        for pattern, values in zip(PATTERNS, (ordered, ordered[::-1], duplicates, xs), strict=True):
            rows[f"{name}/{pattern}"] = (values, starts)
    return rows


def selector_balance(events):
    """Cost over scan for a clean cache selector, relative to increasing values."""
    e = Counter(events)
    # A cold seed adds lookup, seed, write and eventual discard. An
    # increasing hit costs 5 instead of 15. Expiry costs 21 instead of 5.
    schedule_cost = (5 * e["dispatch"] + e["switch"] + e["fallback"] + e["invalidate"]
                     + 4 * (e["seed"] - e["expired"]) - 10 * e["expiration_test"])
    penalty = 16 * e["expired"]
    saved = e["expiration_test"] - e["expired"] - (e["cache_write"] - e["seed"])
    return {"increasing_vs_scan": schedule_cost, "expiration_penalty": penalty,
            "writes_avoided": saved, "delta_vs_scan": schedule_cost + penalty - saved}


def cache_balance(events):
    """Fixed cache minus scan with one eventual discard per seed."""
    hits = events["expiration_test"] - events["expired"]
    updates = events["cache_write"] - events["seed"]
    # Seed adds detect, remember, lookup, seed, write and discard.
    # Gaps invalidate. Expiry tests and removes the outgoing winner.
    # A hit saves seven reads and six compares less four control events.
    overhead = (6 * events["initialize"] + 7 * events["invalidate"]
                + 8 * events["expired"] + updates)
    return {"reuses": hits, "updates": updates, "rescans": events["seed"],
            "expired": events["expired"], "gaps": events["invalidate"],
            "reuses_for_strict_gain_at_same_overhead": overhead // 9 + 1,
            "delta_vs_scan": overhead - 9 * hits}


def evaluate(rows, policy, *, detail=False):
    events = Counter()
    traces = {}
    rejected = []
    for name, row in rows.items():
        result = checked(*row, policy)
        if result.rolled_back:
            rejected.append(name)
        events.update(result.events)
        traces[name] = {"cost": result.cost, "switches": result.events["switch"]}
        if detail:
            trace = traces[name]
            trace["events"] = dict(result.events)
            trace["checking_included"] = checking_cost([trace])
            if policy == "cache" or policy in CACHE_RULES:
                trace["expired"] = result.events["expired"]
        if policy == "cache":
            traces[name]["balance"] = cache_balance(result.events)
    return {"policy": policy, "cost": sum(events.values()), "events": dict(events),
            "traces": traces, "rejected": rejected}


def compare(rows, variants, fixed=FIXED, *, detail=False):
    runs = {label: evaluate(rows, policy, detail=detail) for label, policy in variants.items()}
    best = min(fixed, key=lambda label: runs[label]["cost"])
    for run in runs.values():
        run["regret"] = run["cost"] - runs[best]["cost"]
        for name, trace in run["traces"].items():
            trace["regret"] = trace["cost"] - min(
                runs[p]["traces"][name]["cost"] for p in fixed)
    return {"best_fixed": best, "runs": runs}


def checking_cost(runs):
    return sum(run["events"][key] for run in runs
               for key in ("oracle_validation", "oracle_scan", "check"))


def synthesize(pilot=ORIGINAL):
    rows = panel(TRAIN, TRAIN_STEPS)
    controls = {p: p for p in pilot.fixed}
    winner = pilot.rules[0]
    comparison = compare(rows, {**controls, "before": winner}, pilot.fixed)
    runs = comparison["runs"]
    if runs["before"]["rejected"]:
        raise RuntimeError("invalid initial selector")
    # Reuse the original rule's score. Ties retain the earlier rule.
    scores = {winner: runs["before"]}
    for rule in pilot.rules[1:]:
        trial = evaluate(rows, rule)
        scores[rule] = trial
        if not trial["rejected"] and trial["cost"] < scores[winner]["cost"]:
            winner = rule
    # One proposal and ranking operation per rule, including rejected ones.
    generation = 2 * len(scores)
    attempts = [runs[p] for p in pilot.fixed] + list(scores.values())
    return winner, {
        "initial": comparison, "thresholds": [
            {k: run[k] for k in ("policy", "cost", "rejected")} for run in scores.values()
        ],
        "generation_and_ranking": generation,
        "checking_included": checking_cost(attempts),
        "cost": generation + sum(r["cost"] for r in attempts),
    }


def economics(setup, after, baseline):
    saving = baseline - after
    return {"saving_per_panel": saving, "net_first_panel": saving - setup,
            "panels_to_strict_gain": setup // saving + 1 if saving > 0 else None}


def experiment(pilot=ORIGINAL):
    if pilot.disjoint_schedules:
        check_partition(pilot.held)
    frozen, training = synthesize(pilot)
    variants = {p: p for p in pilot.fixed}
    variants.update(before=pilot.rules[0], after=frozen)
    paired = pilot.paired_seed is not None
    if paired and (pilot.rules[0], frozen) != (2, "cache-2"):
        raise RuntimeError("paired selectors changed")
    rows = paired_panel(pilot) if paired else panel(pilot.held, HELD_STEPS)
    held = compare(rows, variants, pilot.fixed, detail=paired)
    runs = held["runs"]
    if runs["before"]["rejected"]:
        raise RuntimeError("initial selector mismatch on evaluation rows")
    # Charge the experiment for all comparator replays as well as training.
    controls = sum(runs[p]["cost"] for p in (*pilot.fixed, "before"))
    setup = training["cost"] + controls
    after = runs["after"]
    against_fixed = economics(setup, after["cost"], runs[held["best_fixed"]]["cost"])
    against_before = economics(setup, after["cost"], runs["before"]["cost"])
    if after["rejected"]:
        decision = "reject mismatch"
        against_fixed = against_before = None
    elif min(against_fixed["net_first_panel"], against_before["net_first_panel"]) <= 0:
        decision = "reject cost"
    else:
        decision = "eligible for review"
    metrics = {"training": training, "frozen_threshold": CACHE_RULES.get(frozen, frozen),
               pilot.scope: held, f"{pilot.scope}_control_cost": controls,
               "end_to_end": setup + after["cost"],
               "vs_best_fixed": against_fixed, "vs_before": against_before,
               "decision": decision, "retained": "scan"}
    if "cache" in pilot.fixed:
        metrics["frozen_strategy"] = "cache" if frozen in CACHE_RULES else "deque"
        metrics["fixed_cache_balance"] = cache_balance(Counter(runs["cache"]["events"]))
        metrics["checking_included"] = training["checking_included"] + checking_cost(runs.values())
    if paired and not after["rejected"]:
        for name, trace in after["traces"].items():
            balance = selector_balance(trace["events"])
            scan = runs["scan"]["traces"][name]["cost"]
            rising = after["traces"][name.rsplit("/", 1)[0] + "/increasing"]["cost"]
            if (balance["delta_vs_scan"] != trace["cost"] - scan
                    or balance["increasing_vs_scan"] != rising - scan):
                raise RuntimeError("paired cost mismatch")
            trace["balance"] = balance
        metrics["selector_balance"] = selector_balance(after["events"])
    return metrics


def report(pilot=ORIGINAL):
    outputs = {}
    for policy in (*pilot.fixed, *pilot.rules):
        run = checked(*FIXTURE, policy)
        if run.rolled_back or run.outputs != EXPECTED:
            raise RuntimeError("fixture mismatch")
        outputs[str(policy)] = run.outputs
    metrics = experiment(pilot)
    paired = pilot.paired_seed is not None
    result = {
        "schema": "sloprove-bench-v1", "workload": "max8-v1",
        "variant": pilot.variant, "status": "fixture",
        "correct": not metrics[pilot.scope]["runs"]["after"]["rejected"],
        "target": "offline Python event model v1", "python": platform.python_version(),
        "verification": "ordered host oracle comparison only, no max8 Lean proof",
        "units": "modeled events, switches and whole panels",
        "inputs": {"samples": FIXTURE[0], "starts": FIXTURE[1],
                   "generator": "LCG32 v1", "training": TRAIN, "training_steps": TRAIN_STEPS},
        "fixture_outputs": outputs, "metrics": metrics,
    }
    if paired:
        result["inputs"].update(
            reused_schedules={name: runs for name, _, runs in pilot.held},
            diagnostic_steps=HELD_STEPS, shared_seed=pilot.paired_seed,
            patterns=PATTERNS, duplicates=[MIN_I32, MAX_I32],
            sampling="LCG prefix through last start + 7, sorted both ways or in original order",
        )
    else:
        result["inputs"].update(held_out=pilot.held, held_out_steps=HELD_STEPS)
    if pilot.disjoint_schedules and not paired:
        result["inputs"]["partition"] = {
            "group": "repeated strides up to cyclic rotation",
            "excluded_prior_panels": {p.variant: p.held for p in (ORIGINAL, CACHED)},
        }
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--cache", dest="pilot", action="store_const", const=CACHED,
                       help="run the expanded cache search")
    modes.add_argument("--holdout", dest="pilot", action="store_const", const=HOLDOUT,
                       help="replay the cache search on disjoint stride schedules")
    modes.add_argument("--paired", dest="pilot", action="store_const", const=PAIRED,
                       help="cross six previously tested schedules with four value patterns")
    parser.set_defaults(pilot=ORIGINAL)
    print(json.dumps(report(parser.parse_args().pilot), sort_keys=True))
