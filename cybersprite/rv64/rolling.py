"""Check offline RV64 ROLL 8 traces for two interleaved COUNT_LT 7 jobs."""

import argparse
import json
import subprocess
import sys

if __package__:
    from . import compare as rv, footprint as fp, mcu
else:
    import compare as rv
    import footprint as fp
    import mcu


FORMAT = "rv64-roll8-mcu-v1"
POLICIES = ("full", "rolling", "trial", "rolling_swap", "trial_swap")
SEEDS = ([6, 7, 7, 7, 7, 7, 7, 7], [7, 6, 7, 7, 7, 7, 7, 7])
# Two (u16 end, u8 history, u8 count) slots, shared private staging,
# and two pinned i32[8] input rings. Values are (minimum bytes, alignment).
ALLOCATIONS = {"reuse": (8, 2), "stage": (4, 2), "windows": (64, 4)}


def frames(work):
    """Pin both seeds and the first equal-count challenge outside the run logs."""
    rv.require(type(work) is list and 1 <= len(work) <= rv.MAX_CALLS // 16 - 1, "round count")
    streams = [[], []]
    for turn, pair in enumerate([list(SEEDS), *work]):
        rv.require(type(pair) is list and len(pair) == 2, "job pair")
        for index, incoming in enumerate(pair):
            if turn:
                rv.require(type(incoming) is list and len(incoming) in (1, 2), "stride")
                rv.require(all(rv.integer(x, -(1 << 31), (1 << 31) - 1) for x in incoming),
                           "signed input")
                if turn == 1:
                    rv.expect(incoming, [7] * len(incoming), "first append")
            stream = streams[index]
            stream.extend(incoming)
            yield "AB"[index], len(stream), stream[-8:], incoming


def oracle(window):
    """Direct signed recount in chronological order, independent of the slide."""
    bits = [int(x < 7) for x in window]
    return sum(bit << i for i, bit in enumerate(bits)), sum(bits)


def attempt(kind, before, values, single):
    history, count = (0, 0) if kind == "full" else before[1:]
    calls = []
    for x in values:
        bit = rv.completion(single, x, 0)[2]
        calls.append([x, bit])
        count += bit - (history & 1)
        history = (history >> 1) | (bit << 7)
    return [kind, calls, history, count]


def replay(rows, plan, policy, single):
    return replay_rows(rows, plan, single, "" if policy == "full" else "AB",
                       "AB" if policy.endswith("_swap") else "",
                       allow_bypass=policy.startswith("trial"))


def replay_rows(rows, plan, single, cached, corrupt, *, allow_bypass=False):
    """Start with empty windows. Policy and fault targets come from the caller."""
    rv.require(type(rows) is list and len(rows) == len(plan), "frame count")
    states = {"A": None, "B": None}
    counts = {"A": [], "B": []}
    body = slides = retries = 0
    for i, (row, (job, end, window, incoming)) in enumerate(zip(rows, plan)):
        rv.fields(row, "job before attempts veto commit")
        rv.expect(row["job"], job, "job order")
        before = states[job]
        if i in (2, 3) and job in corrupt:
            # Substitute the opposite seed byte, even for a single cached job.
            before[1] = oracle(plan[3 - i][2])[0]
        rv.expect(row["before"], before, "prior job state")
        attempts = row["attempts"]
        rv.require(type(attempts) is list and 1 <= len(attempts) <= 2 and
                   type(attempts[0]) is list and len(attempts[0]) == 4, "attempt shape")
        kind = attempts[0][0]
        if job not in cached or i < 2:
            rv.expect(kind, "full", "full recount")
        elif not allow_bypass or i < 4:
            rv.expect(kind, "slide", "required slide")
        else:
            rv.require(kind in ("slide", "full"), "trial choice")

        # Validate the *source* state. Two wrong low bits can disappear
        # together and give the correct successor even for a stale slide.
        stale = before is not None and before != [end - len(incoming), *oracle(plan[i - 2][2])]
        rv.expect(row["veto"], stale, "stale veto")
        values = incoming if kind == "slide" else window
        expected = [attempt(kind, before, values, single)]
        if stale:
            expected.append(attempt("full", None, window, single))
        rv.expect(attempts, expected, "private attempts")
        final = expected[-1]
        rv.expect(final[2:], list(oracle(window)), "signed recount")
        rv.expect(row["commit"], [[job, end, final[0], *final[2:]]], "publication")
        if job in cached:
            states[job] = [end, *final[2:]]
        counts[job].append(final[3])
        body += sum(len(entry[1]) for entry in expected)
        slides += kind == "slide"
        retries += stale
    rv.require(body <= rv.MAX_CALLS, "block count")
    return dict(counts=counts, publications=len(rows), slides=slides, retries=retries, body=body)


def check_boundary(run, doc, reserved):
    rv.expect(run["call"], [doc["single"], False, 2], "fresh single contract")
    peak = run["peak_ram"]
    rv.require(peak is None or rv.integer(peak, reserved, doc["sram"]["size"]), "peak RAM")
    snapshots = run["snapshots"]
    rv.require(type(snapshots) is list and len(snapshots) == len(doc["stacks"]), "snapshot count")
    return [fp.stack_observation(s, obs) for s, obs in zip(doc["stacks"], snapshots)]


def check_run(run, plan, policy, doc, single, reserved, monitored):
    rv.fields(run, "call rows peak_ram snapshots instructions")
    stacks = check_boundary(run, doc, reserved)
    result = replay(run["rows"], plan, policy, single)
    cost = run["instructions"]
    if cost is not None:
        rv.fields(cost, "total startup " + " ".join(fp.CHARGES))
        for key, value in cost.items():
            fp.unsigned(value, key)
        rv.require(cost["total"] == result["body"] + cost["startup"] +
                   sum(cost[k] for k in fp.CHARGES), "instruction total")
        rv.require(all(cost[k] for k in ("startup", "dispatch", "check", "other")), "missing charge")
        rv.require((cost["monitor"] > 0) == monitored, "monitor charge")
        rv.require((cost["recovery"] > 0) == bool(result["retries"]), "recovery charge")
        rv.require((cost["reuse"] > 0) == (policy != "full"), "reuse charge")
    return dict(result, peak_ram=run["peak_ram"], stacks=stacks, total=None if cost is None else cost["total"])


def memory(doc, blocks, allocations):
    layout, loads = mcu.memory(doc, blocks, allocations)
    for key, (size, alignment) in allocations.items():
        start, end = doc[key]
        rv.require(start % alignment == 0 and end - start >= size, key + " allocation")
    return layout, loads


def audit(doc, blocks):
    rv.fields(doc, "format unit elf pair single flash sram copies zeros stacks reuse stage "
                   "windows other loads work")
    rv.require(doc["format"] == FORMAT and doc["unit"] == "bytes", "rolling format or unit")
    layout, loads = memory(doc, blocks, ALLOCATIONS)
    plan = list(frames(doc["work"]))
    for mode, load in loads.items():
        evidence = doc["loads"][mode]["runs"]
        rv.fields(evidence, " ".join(POLICIES))
        runs = load["runs"] = {}
        for policy in POLICIES:
            try:
                runs[policy] = check_run(evidence[policy], plan, policy, doc, blocks[1],
                                         load["reserved"], mode == "on")
                if mode == "on":
                    rv.require(evidence[policy]["rows"] == doc["loads"]["off"]["runs"][policy]["rows"],
                               "changed with monitor")
                    runs[policy]["minus_off"] = fp.delta(runs[policy], loads["off"]["runs"][policy])
            except ValueError as exc:
                raise ValueError(f"{mode} {policy} {exc}") from exc
        for policy, run in runs.items():
            fixed = runs["rolling_swap" if policy.endswith("_swap") else "rolling"]
            run["minus_full"] = fp.delta(run, runs["full"])
            run["minus_rolling"] = fp.delta(run, fixed)
            differences = (run["minus_full"], run["minus_rolling"])
            run["minus_best"] = None if None in differences else max(differences)
    return mcu.admission(layout, loads, doc["sram"]["budget"])


def sample_rows(plan, policy):
    """Build logs by slicing whole windows, without the auditor's bit shifts."""
    rows = []
    for i, (job, end, window, incoming) in enumerate(plan):
        stale = policy.endswith("_swap") and i in (2, 3)
        before = None
        if i >= 2 and policy != "full":
            prior = plan[3 - i if stale else i - 2][2]
            before = [end - len(incoming), *oracle(prior)]
        # One deliberate bypass on A tests a different choice from B.
        slide = before is not None and not (policy.startswith("trial") and i == 4)
        attempts = []
        if slide:
            candidate = prior[len(incoming):] + incoming
            attempts.append(["slide", [[x, int(x < 7)] for x in incoming], *oracle(candidate)])
        if not slide or stale:
            attempts.append(["full", [[x, int(x < 7)] for x in window], *oracle(window)])
        rows.append(dict(job=job, before=before, attempts=attempts, veto=stale,
                         commit=[[job, end, attempts[-1][0], *oracle(window)]]))
    return rows


def sample(blocks, work=None):
    """Synthetic layout, paths and assigned charges, with no guest execution."""
    doc = mcu.sample(blocks)
    if work is None:
        work = [[[7], [7]], [[-2147483648, 7], [2147483647]], [[6], [7, -1]]]
    plan = list(frames(work))
    base = doc["sram"]["base"]
    top = doc["stacks"][0]["end"]
    doc.update(format=FORMAT, work=work, reuse=[base + 16, base + 24],
               stage=[base + 24, base + 32], windows=[top, top + 64])
    doc["sram"]["budget"] = 400
    for mode, load in doc["loads"].items():
        if mode == "on":
            load["monitor"] = [top + 64, top + 96]
        templates = load["runs"]
        load["runs"] = {}
        for policy in POLICIES:
            rows = sample_rows(plan, policy)
            swap = policy.endswith("_swap")
            template = "veto" if swap else "fixed" if policy == "full" else "adaptive"
            snapshots = [dict(obs) for obs in templates[template]["snapshots"]]
            count = len(rows)
            cost = dict(startup=12, dispatch=count, check=count * (2 if policy.startswith("trial") else 1),
                        recovery=8 if swap else 0, reuse=0 if policy == "full" else 2 * count,
                        monitor=count if mode == "on" else 0, other=4 * count)
            cost["total"] = sum(cost.values()) + sum(len(a[1]) for r in rows for a in r["attempts"])
            load["runs"][policy] = dict(call=[doc["single"], False, 2], rows=rows, peak_ram=None,
                                        snapshots=snapshots, instructions=cost)
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true", help="emit a synthetic input document")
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
        print(f"RV64 rolling audit failed: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
