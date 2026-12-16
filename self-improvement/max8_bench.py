"""Run the fixed offline max8-v1 experiment and emit one fixture report."""
from collections import Counter
from itertools import accumulate, cycle, islice
import json
import platform

from max8 import BEFORE, FIXED, THRESHOLDS, checked
from max8_spec import EXPECTED, FIXTURE

# Each descriptor gives a name, sample seed and repeated (stride, count) runs.
TRAIN = (("unit", 11, ((1, 1),)), ("gap", 12, ((8, 1),)),
         ("alternate", 13, ((1, 1), (8, 1))), ("short", 14, ((1, 4), (8, 4))),
         ("long", 15, ((1, 16), (8, 16))))
HELD = (("stride1", 21, ((1, 1),)), ("stride8", 22, ((8, 1),)),
        ("alternating", 23, ((1, 1), (8, 1))), ("block8", 24, ((1, 8), (8, 8))),
        ("block64", 25, ((1, 64), (8, 64))), ("block512", 26, ((1, 512), (8, 512))))
TRAIN_STEPS, HELD_STEPS = 128, 1024


def panel(descriptors, transitions):
    rows = {}
    for name, seed, runs in descriptors:
        pattern = tuple(stride for stride, count in runs for _ in range(count))
        starts = tuple(accumulate(islice(cycle(pattern), transitions), initial=0))
        xs = []
        state = seed
        for _ in range(starts[-1] + 8):
            state = (1664525 * state + 1013904223) % 2**32
            xs.append(state - 2**31)
        rows[name] = (tuple(xs), starts)
    return rows


def evaluate(rows, policy):
    events = Counter()
    traces = {}
    rejected = []
    for name, row in rows.items():
        result = checked(*row, policy)
        if result.rolled_back:
            rejected.append(name)
        events.update(result.events)
        traces[name] = {"cost": result.cost, "switches": result.events["switch"]}
    return {"policy": policy, "cost": sum(events.values()), "events": dict(events),
            "traces": traces, "rejected": rejected}


def compare(rows, variants):
    runs = {label: evaluate(rows, policy) for label, policy in variants.items()}
    best = min(FIXED, key=lambda label: runs[label]["cost"])
    for run in runs.values():
        run["regret"] = run["cost"] - runs[best]["cost"]
        for name, trace in run["traces"].items():
            trace["regret"] = trace["cost"] - min(
                runs[p]["traces"][name]["cost"] for p in FIXED)
    return {"best_fixed": best, "runs": runs}


def synthesize():
    rows = panel(TRAIN, TRAIN_STEPS)
    comparison = compare(rows, {"scan": "scan", "deque": "deque", "before": BEFORE})
    runs = comparison["runs"]
    if runs["before"]["rejected"]:
        raise RuntimeError("invalid initial selector")
    # Reuse the original rule's score. Ties retain the earlier threshold.
    winner = BEFORE
    scores = {BEFORE: runs["before"]}
    for threshold in THRESHOLDS[1:]:
        trial = evaluate(rows, threshold)
        scores[threshold] = trial
        if not trial["rejected"] and trial["cost"] < scores[winner]["cost"]:
            winner = threshold
    # One proposal and ranking operation per rule, including rejected ones.
    generation = 2 * len(scores)
    attempts = [runs[p] for p in FIXED] + list(scores.values())
    return winner, {
        "initial": comparison, "thresholds": [
            {k: run[k] for k in ("policy", "cost", "rejected")} for run in scores.values()
        ],
        "generation_and_ranking": generation,
        "checking_included": sum(r["events"][k] for r in attempts
                                 for k in ("oracle_validation", "oracle_scan", "check")),
        "cost": generation + sum(r["cost"] for r in attempts),
    }


def economics(setup, after, baseline):
    saving = baseline - after
    return {"saving_per_panel": saving, "net_first_panel": saving - setup,
            "panels_to_strict_gain": setup // saving + 1 if saving > 0 else None}


def experiment():
    frozen, training = synthesize()
    held = compare(panel(HELD, HELD_STEPS), {"scan": "scan", "deque": "deque",
                                            "before": BEFORE, "after": frozen})
    runs = held["runs"]
    if runs["before"]["rejected"]:
        raise RuntimeError("initial selector mismatch on held-out rows")
    # Charge the experiment for all comparator replays as well as training.
    controls = sum(runs[p]["cost"] for p in (*FIXED, "before"))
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
    return {"training": training, "frozen_threshold": frozen, "held_out": held,
            "held_out_control_cost": controls, "end_to_end": setup + after["cost"],
            "vs_best_fixed": against_fixed, "vs_before": against_before,
            "decision": decision, "retained": "scan"}


def report():
    outputs = {}
    for policy in (*FIXED, *THRESHOLDS):
        run = checked(*FIXTURE, policy)
        if run.rolled_back or run.outputs != EXPECTED:
            raise RuntimeError("fixture mismatch")
        outputs[str(policy)] = run.outputs
    metrics = experiment()
    return {
        "schema": "sloprove-bench-v1", "workload": "max8-v1",
        "variant": "causal-threshold-v1", "status": "fixture",
        "correct": not metrics["held_out"]["runs"]["after"]["rejected"],
        "target": "offline Python event model v1", "python": platform.python_version(),
        "verification": "ordered host oracle comparison only, no max8 Lean proof",
        "units": "modeled events, switches and whole panels",
        "inputs": {"samples": FIXTURE[0], "starts": FIXTURE[1],
                   "generator": "LCG32 v1", "training": TRAIN, "training_steps": TRAIN_STEPS,
                   "held_out": HELD, "held_out_steps": HELD_STEPS},
        "fixture_outputs": outputs, "metrics": metrics,
    }


if __name__ == "__main__":
    print(json.dumps(report(), sort_keys=True))
