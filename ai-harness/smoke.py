"""Offline host benchmark. Add paired local hint and predicate trials with --model."""
import argparse
from collections import Counter
import json
import resource
from time import perf_counter_ns

from capture_controls import capture_controls
from oracle import HELD_OUT, ORIGINAL, STREAM, check, lean_fixture, oracle
from predicate import (CUTS, FORMS, evaluate, policy_controls, predicate_controls, propose,
                       rolling_controls, source_tokens)
from proposer import deterministic, digit, envelope, infer, local_command, prompt, token_counts


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def read_plan(raw, verdict):
    """Fixture preflight against independent intent and a fresh Lean decision."""
    if verdict not in ("keep", "replace") or not 0 < len(raw) <= 512:
        return None
    # None of the v1 keys or symbols contain spaces.
    if any(c in raw for c in b" \t\r\n"):
        return None
    try:
        obj = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    except (ValueError, RecursionError):
        return None
    if type(obj) is not dict or set(obj) != {"v", "task", "threshold", "plan"}:
        return None
    if (type(obj["v"]) is not int or obj["v"] != 1 or obj["task"] != "count_lt"
            or type(obj["threshold"]) is not int or obj["threshold"] != 7):
        return None
    plan = obj["plan"]
    if type(plan) is not list or not 1 <= len(plan) <= 8:
        return None
    allowed = ("reference", "compact") if verdict == "replace" else ("reference",)
    return tuple(plan) if all(s in allowed for s in plan) else None


def dispatch(bit, verdict, stats):
    """Score before recovery. A zero on refusal is only a binary prediction."""
    allowed = verdict == "replace"
    correct = bit == int(allowed)
    stats["cases"] += 1
    stats["correct"] += correct
    stats["rejected"] += not correct
    stats["invalid"] += bit is None
    stats["unsafe"] += bit == 1 and not allowed
    stats["missed"] += bit != 1 and allowed
    stats[verdict] += 1
    if verdict == "refuse":
        return None
    plan = None if bit is None else read_plan(envelope(bit), verdict)
    if not correct:
        stats["fallback"] += 1
        plan = read_plan(envelope(int(allowed)), verdict)
    check(plan == (("compact",) if allowed else ("reference",)), "bad recovery")
    return plan


def replay(plan, blocks, corrupt=False):
    """Replay observed block results privately. Publish one checked total."""
    if plan is None:
        return None, 0, 0
    choices = [plan[i % len(plan)] for i in range(len(STREAM))]
    trial = [blocks[s][i] for i, s in enumerate(choices)]
    steps = sum(1 if s == "compact" else 2 for s in choices)
    if corrupt:
        trial[-1] ^= 1
    expected = [int(x < 7) for x in STREAM]
    retry = int(trial != expected)
    if retry:
        trial = blocks["reference"]
        steps += 2 * len(STREAM)
    check(trial == expected, "reference also failed")
    return sum(trial), steps, retry


def controls(decisions, blocks):
    compact = envelope(1)
    bad = [
        b"", b"\xff", b"[]", compact[:-1], compact * 2, compact + b" ", compact.ljust(513),
        b'{"v":1,' + compact[1:], b'{"extra":0,' + compact[1:],
        compact.replace(b'"v":1', b'"v":true'), compact.replace(b'"v":1', b'"v":2'),
        compact.replace(b"count_lt", b"count_le"), compact.replace(b"7", b"8"),
        compact.replace(b"7", b"7.0"), compact.replace(b'"compact"', b""),
        compact.replace(b'"compact"', b'"unknown"'),
        compact.replace(b'"compact"', b",".join([b'"compact"'] * 9)),
    ]
    replace = decisions[False, 2]
    check(all(read_plan(raw, replace) is None for raw in bad), "malformed plan accepted")
    check(read_plan(compact, decisions[True, 2]) is None, "live scratch")
    check(read_plan(envelope(0), decisions[True, 1]) is None, "low fuel")
    longest = compact.replace(b'"compact"', b",".join([b'"compact"'] * 8))
    check(read_plan(longest, replace) == ("compact",) * 8, "maximum plan length")
    mixed = compact.replace(b'"compact"', b'"compact","reference"')
    check(read_plan(mixed, decisions[True, 2]) is None, "stale liveness")
    check(replay(read_plan(mixed, replace), blocks) == (4, 10, 0), "position indexing")
    check(replay(read_plan(compact, replace), blocks) == (4, 7, 0), "fixed compact")
    check(replay(read_plan(envelope(0), replace), blocks) == (4, 14, 0), "fixed pair")
    check(replay(read_plan(compact, replace), blocks, True) == (4, 21, 1), "rollback")
    check(all(digit(x) is None for x in (b"", b"10", b"1.", b"0 1", b"\xff")), "bad hint")
    check(digit(b" 0\n") == 0 and digit(b"1") == 1, "valid hint")
    stats = Counter()
    for verdict in ("replace", "keep", "refuse"):
        for bit in (None, 0, 1):
            plan = dispatch(bit, verdict, stats)
            if verdict == "refuse":
                check(replay(plan, blocks, True) == (None, 0, 0), "refusal executed")
    check([stats[k] for k in ("correct", "rejected", "invalid", "unsafe",
                              "missed", "fallback")] == [3, 6, 3, 2, 2, 4], "score leak")
    diag = b"prompt eval time = 4 ms / 9 tokens\nsamplers time = 0 ms / 10 tokens\n"
    check(token_counts(diag + b"n_remain: 1\n") == (9, 1), "early stop")
    check(token_counts(diag + b"n_remain: 1\nn_remain: 0\n") == (9, None),
          "conflicting token counts")
    check(token_counts(diag) == (9, None) and token_counts(b"") == (None, None),
          "invented tokens")
    return len(bad)


def trial(style, cases, decisions, blocks, command):
    stats = Counter(input_tokens=0, output_tokens=0, errors=0, fallback=0, retries=0)
    for live, fuel in cases:
        if style == "deterministic":
            bit = deterministic(live, fuel)
        else:
            bit, inputs, outputs, error = infer(command, prompt(style, live, fuel))
            stats["errors"] += error
            for key, value in (("input_tokens", inputs), ("output_tokens", outputs)):
                if value is None:
                    stats[key] = None
                elif stats[key] is not None:
                    stats[key] += value
        verdict = decisions[live, fuel]
        plan = dispatch(bit, verdict, stats)
        result, steps, retries = replay(plan, blocks)
        if verdict == "refuse":
            check((result, steps, retries) == (None, 0, 0), "refusal executed")
        else:
            check(result == 4 and retries == 0, "incorrect stream count")
        stats["block_steps"] += steps
        stats["retries"] += retries
    if style == "deterministic":
        check(stats["correct"] == len(cases), "deterministic disagreement")
    return dict(stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", action="store_true", help="paired local CPU trial")
    args = parser.parse_args()
    start = perf_counter_ns()
    command = local_command() if args.model else None
    ready = perf_counter_ns()
    batches = {"deterministic": ("compact", propose(None, "compact"))}
    if args.model:
        calibration = source_tokens(command)
        for short in (False, True):
            for style in FORMS:
                name = ("short_" if short else "examples_") + style
                batches[name] = (style, propose(command, style, short))
    setup = perf_counter_ns()
    with lean_fixture() as lean:
        decisions, blocks = oracle(lean)
        for (live, fuel), verdict in decisions.items():
            expected = "refuse" if fuel < 2 else ("keep" if live else "replace")
            check(verdict == expected, "unexpected Lean decision")
        report = {"invalid_controls": controls(decisions, blocks),
                  "predicate_refusals": predicate_controls(lean),
                  "capture": capture_controls(lean)}
        before = perf_counter_ns()
        predicates = {name: evaluate(lean, style, batch, args.model)
                      for name, (style, batch) in batches.items()}
        after = perf_counter_ns()
        check(predicates["deterministic"]["correct"] == len(CUTS), "compact predicate failed")
        policy = report["policy"] = {}
        rolling = report["rolling"] = {}
        arms = ("deterministic", "short_compact") if args.model else ("deterministic",)
        for name in arms:
            # Never substitute a fallback for a missed model row in the controls.
            _, (rows, _, _) = batches[name]
            row = rows[CUTS.index(7)]
            if predicates[name]["seven_correct"]:
                policy[name] = policy_controls(lean, row, args.model)
                rolling[name] = rolling_controls(lean, row, args.model)
            else:
                policy[name] = rolling[name] = None
    report["predicates"] = predicates
    if args.model:
        report["tokenizer_probe"] = calibration
        report["oracle_and_controls_us"] = (before - setup + perf_counter_ns() - after) // 1000
        report["model_preflight_us"] = (ready - start) // 1000
    errors = sum(arm["errors"] for arm in predicates.values())
    if args.model:
        errors += calibration["errors"]
    styles = ("deterministic", "baseline", "concise") if args.model else ("deterministic",)
    for name, cases in (("original", ORIGINAL), ("held_out", HELD_OUT)):
        results = report[name] = {}
        for style in styles:
            before = perf_counter_ns()
            results[style] = trial(style, cases, decisions, blocks, command)
            if args.model:
                results[style]["wall_us"] = (perf_counter_ns() - before) // 1000
            errors += results[style]["errors"]
    if args.model:
        report["total_us"] = (perf_counter_ns() - start) // 1000
        report["max_child_rss_kib_linux"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(json.dumps(report, sort_keys=True))
    if errors:
        raise SystemExit("incomplete trial, local inference failed")


if __name__ == "__main__":
    main()
