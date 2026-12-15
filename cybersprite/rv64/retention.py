"""Audit per-job ROLL 8 preferences and cumulative costs over a pinned replay."""

import argparse
import json
import subprocess
import sys

if __package__:
    from . import compare as rv, footprint as fp, mcu, rolling
else:
    import compare as rv
    import footprint as fp
    import mcu
    import rolling


FORMAT = "rv64-roll8-retention-v1"
FIXED = ("FF", "FR", "RF", "RR")
POLICIES = (*FIXED, "trial")
ALLOCATIONS = dict(rolling.ALLOCATIONS, preferences=(2, 2))
RESET = 9
FAULT = 3
CHARGES = (*fp.CHARGES, "startup", "selection", "reset")


def workload():
    """Four invocations each way, then replay the first two after reset."""
    return [[[[7] * a, [7] * b], [[-2147483648, 7][:a], [2147483647, -1][:b]]]
            for a, b in [(1, 2)] * 4 + [(2, 1)] * 4 + [(1, 2)] * 2]


def charge(cost, index, trial, monitored, result, prefix):
    rv.fields(cost, "total cumulative " + " ".join(CHARGES))
    for key, value in cost.items():
        fp.unsigned(value, key)
    required = dict(dispatch=True, check=True, other=True, startup=index == 1,
                    selection=trial, reset=index == RESET, monitor=monitored,
                    recovery=bool(result["retries"]), reuse=bool(result["slides"]))
    for key, active in required.items():
        rv.require(bool(cost[key]) == active, key + " charge")
    total = result["body"] + sum(cost[k] for k in CHARGES)
    rv.expect(cost["total"], total, "instruction total")
    rv.expect(cost["cumulative"], prefix + total, "instruction prefix")
    return prefix + total


def check_run(run, plans, policy, doc, single, reserved, monitored):
    rv.fields(run, "call steps peak_ram snapshots")
    stacks = rolling.check_boundary(run, doc, reserved)
    steps = run["steps"]
    rv.require(type(steps) is list and len(steps) == len(plans), "invocation count")
    trial = policy == "trial"
    saved = [0, 0]
    prefix = calls = retries = publications = 0
    history = []
    charges = dict.fromkeys(CHARGES, 0)
    for index, (step, plan) in enumerate(zip(steps, plans), 1):
        rv.fields(step, "id reset before selected after rows instructions")
        rv.expect(step["id"], index, "invocation id")
        rv.expect(step["reset"], saved if index == RESET else None, "reset event")
        if index == RESET:
            saved = [0, 0]
        rv.expect(step["before"], saved, "prior preferences")
        selected = "".join("F" if stride == 2 else "R" for stride in saved) if trial else policy
        rv.expect(step["selected"], selected, "selection")
        cached = "".join(job for job, path in zip("AB", selected) if path == "R")
        corrupt = "A" if index == FAULT and "A" in cached else ""
        result = rolling.replay_rows(step["rows"], plan, single, cached, corrupt)
        # Only after both final publications. Learn from the pinned appends,
        # never from the recorded choices, predictions or private attempts.
        if trial:
            saved = [len(frame[3]) for frame in plan[-2:]]
        rv.expect(step["after"], saved, "next preferences")
        calls += result["body"]
        rv.require(calls <= rv.MAX_CALLS, "session block count")
        retries += result["retries"]
        publications += result["publications"]
        cost = step["instructions"]
        prefix = charge(cost, index, trial, monitored, result, prefix)
        for key in charges:
            charges[key] += cost[key]
        history.append(dict(id=index, before=step["before"], selected=selected, after=saved,
                            total=cost["total"],
                            cumulative=prefix, reset_cost=cost["reset"], **result))
    return dict(peak_ram=run["peak_ram"], stacks=stacks, steps=history, body=calls,
                retries=retries, publications=publications, charges=charges, total=prefix)


def compare_prefixes(runs):
    for i, step in enumerate(runs["trial"]["steps"]):
        fixed = {p: runs[p]["steps"][i]["cumulative"] for p in FIXED}
        best = min(fixed.values())
        winners = [p for p in FIXED if fixed[p] == best]
        step.update(best_fixed=winners, minus_best=step["cumulative"] - best)
    runs["trial"]["minus_best"] = runs["trial"]["steps"][-1]["minus_best"]


def audit(doc, blocks):
    rv.fields(doc, "format basis unit elf pair single flash sram copies zeros stacks reuse stage "
                   "windows preferences other loads work")
    rv.require(doc["format"] == FORMAT and doc["unit"] == "bytes", "retention format or unit")
    rv.require(doc["basis"] in ("assigned", "reported"), "cost basis")
    work = workload()
    rv.expect(doc["work"], work, "pinned workload")
    plans = [list(rolling.frames(rounds)) for rounds in work]
    layout, loads = rolling.memory(doc, blocks, ALLOCATIONS)
    for mode, load in loads.items():
        evidence = doc["loads"][mode]["runs"]
        rv.fields(evidence, " ".join(POLICIES))
        runs = load["runs"] = {}
        for policy in POLICIES:
            try:
                run = check_run(evidence[policy], plans, policy, doc, blocks[1],
                                load["reserved"], mode == "on")
            except ValueError as exc:
                raise ValueError(f"{mode} {policy} {exc}") from exc
            if mode == "on":
                run["minus_off"] = fp.delta(run, loads["off"]["runs"][policy])
            runs[policy] = run
        compare_prefixes(runs)
    return dict(mcu.admission(layout, loads, doc["sram"]["budget"]), basis=doc["basis"])


def sample_run(template, work, policy, monitored):
    """Script the expected choices separately from the audit's state machine."""
    trial = policy == "trial"
    paths = ("RR", "RF", "RF", "RF", "RF", "FR", "FR", "FR", "RR", "RF")
    steps = []
    saved = [0, 0]
    total = 0
    for index, rounds in enumerate(work, 1):
        reset = saved if index == RESET else None
        before = [0, 0] if reset is not None else saved
        selected = paths[index - 1] if trial else policy
        plan = list(rolling.frames(rounds))
        full = rolling.sample_rows(plan, "full")
        rolling_rows = rolling.sample_rows(plan, "rolling")
        fault = index == FAULT and selected[0] == "R"
        if fault:
            rolling_rows[2] = rolling.sample_rows(plan, "rolling_swap")[2]
        rows = [rolling_rows[i] if selected[i % 2] == "R" else full[i] for i in range(len(plan))]
        if trial:
            saved = [len(values) for values in rounds[0]]
        # Assigned example charges. Include private work even on a veto.
        body = sum(len(a[1]) for r in rows for a in r["attempts"])
        incoming = sum(len(r["attempts"][0][1]) for r in rows if r["attempts"][0][0] == "slide")
        cost = dict(startup=12 if index == 1 else 0, dispatch=6, check=6, other=24,
                    monitor=6 if monitored else 0, reuse=4 * selected.count("R") + 3 * incoming,
                    recovery=4 if fault else 0, selection=2 if trial else 0,
                    reset=(3 if trial else 1) if reset is not None else 0)
        cost["total"] = body + sum(cost.values())
        total += cost["total"]
        cost["cumulative"] = total
        steps.append(dict(id=index, reset=reset, before=before, selected=selected,
                          after=saved.copy(), rows=rows, instructions=cost))
    return dict(call=list(template["call"]), steps=steps, peak_ram=None,
                snapshots=[dict(s) for s in template["snapshots"]])


def sample(blocks):
    doc = rolling.sample(blocks)
    end = doc["windows"][1]
    doc.update(format=FORMAT, basis="assigned", work=workload(), preferences=[end, end + 2])
    doc["loads"]["on"]["monitor"] = [end + 4, end + 36]
    doc["sram"]["budget"] = 404
    for mode, load in doc["loads"].items():
        template = load["runs"]["trial_swap"]
        load["runs"] = {p: sample_run(template, doc["work"], p, mode == "on") for p in POLICIES}
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true", help="emit synthetic retention evidence")
    args = parser.parse_args()
    try:
        doc = None if args.sample else fp.read_input()
        blocks = rv.lean_blocks()
        if args.sample:
            doc = sample(blocks)
        report = audit(doc, blocks)
        print(json.dumps(doc if args.sample else report, separators=(",", ":")))
        return 0 if all(load["fits"] for load in report["loads"].values()) else 1
    except (ValueError, RecursionError, OSError, subprocess.SubprocessError) as exc:
        print(f"RV64 retention audit failed: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
