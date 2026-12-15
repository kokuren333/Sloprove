"""Local COUNT_LT development launcher. Only stdin can contain an offer."""

import json
import re
import subprocess
import sys
from contextlib import nullcontext
from dataclasses import asdict

import fair
import fair_roll
import predicate
import roll
import schedule
from plan import COMMON, LEAN, RV64, imports

STREAM = [*LEAN, "--run", "product/os/Stream.lean"]
MAX_OFFER = 33
INTEGER = r"(?:0|-?[1-9][0-9]*)"
WINDOW_INTENTS = (roll.Intent, fair_roll.Intent)
PREDICATES = ("predicate", "predicate-roll")


def integer(s, lo, hi, reason):
    if len(s) <= 11 and re.fullmatch(INTEGER, s) and lo <= int(s) <= hi:
        return int(s)
    raise ValueError(reason)


def requirement(args):
    if not args:
        raise ValueError("usage")
    profile, end = {"fair": (fair, 6), "roll": (roll, 6), "fair-roll": (fair_roll, 8),
                    "predicate": (predicate, 4), "predicate-roll": (roll, 5)
                    }.get(args[0], (schedule, 6))
    if len(args) < end:
        raise ValueError("usage")
    if profile is not schedule:
        _, generation, threshold, csv, *work = args[:end]
        flags = args[end:]
    else:
        generation, threshold, csv, batch, delay, ready, *flags = args
    if not re.fullmatch("[0-9a-f]{8}", generation):
        raise ValueError("invalid_generation")
    if len(csv) > 767:
        raise ValueError("invalid_stream")
    fields = csv.split(",")
    if not 1 <= len(fields) <= 64:
        raise ValueError("invalid_stream")
    samples = tuple(integer(s, -2147483648, 2147483647, "invalid_sample") for s in fields)
    cut = integer(threshold, -64, 63, "unsupported_threshold")
    if profile is not schedule:
        pin = profile.requirement(generation, cut, samples, *work)
        if profile is fair_roll and flags[:1] == ["--session"]:
            if len(flags) < 2:
                raise ValueError("invalid_session")
            pin = fair_roll.session(pin, flags[1])
            flags = flags[2:]
    else:
        if len(fields) != len(ready) or not re.fullmatch("[01]+", ready):
            raise ValueError("invalid_stream")
        pin = schedule.Intent(generation, cut, samples, integer(batch, 1, 8, "invalid_batch"),
                              integer(delay, 1, 8, "invalid_delay"), ready)
    offered = flags[:1] == ["--proposal"]
    if offered:
        flags = flags[1:]
    veto = None
    fail_retry = args[0] in PREDICATES and flags[2:] == ["--fail-retry"]
    if (len(flags) == 2 or fail_retry) and flags[0] == "--veto":
        if profile in (fair, fair_roll):
            if not re.fullmatch("[AB]:(0|[1-9][0-9]?)", flags[1]):
                raise ValueError("invalid_veto")
            job = flags[1][0]
            size = len(pin.starts[job]) if profile is fair_roll else len(samples)
            veto = (job, integer(flags[1][2:], 0, size - 1, "invalid_veto"))
        else:
            size = len(pin.starts) if profile is roll else len(samples)
            veto = integer(flags[1], 0, size - 1, "invalid_veto")
            if fail_retry:
                veto = schedule.FailedRetry(veto)
    elif flags:
        raise ValueError("usage")
    return pin, offered, veto


def proposal(pin, stdin):
    try:
        data = stdin.read(MAX_OFFER + 1)
    except OSError:
        raise ValueError("proposal_io") from None
    if len(data) > MAX_OFFER:
        raise ValueError("proposal_too_large")
    policy = {fair.Intent: b"FAIR", roll.Intent: b"ROLL", fair_roll.Intent: b"ROLL",
              fair_roll.Session: b"ROLL", schedule.Intent: b"COOP"}[type(pin)]
    m = re.fullmatch(rb"os1:([0-9a-f]{8}):COUNT_LT:(0|-?[1-9][0-9]?):"
                     + policy + rb":([1-9])\n?", data)
    if not m:
        raise ValueError("malformed_proposal")
    generation, threshold, value = m.groups()
    if generation.decode() != pin.generation:
        raise ValueError("stale_generation")
    if not -64 <= int(threshold) <= 63:
        raise ValueError("unsupported_threshold")
    if isinstance(pin, WINDOW_INTENTS):
        return roll.Extension(int(threshold), int(value))
    if isinstance(pin, fair.Intent):
        if int(value) != fair.WAIT:
            raise ValueError("over_budget" if int(value) > fair.WAIT else "unsupported_policy")
        return fair.Extension(int(threshold), int(value))
    if int(value) > pin.max_batch:
        raise ValueError("over_budget")
    return schedule.Extension(int(threshold), int(value))


def checked_blocks(pin, candidate, env, *, pure=False):
    cut = candidate.threshold if candidate else pin.threshold
    args = [*STREAM]
    matches = cut == pin.threshold
    if pure:
        args.extend(["predicate-roll" if isinstance(pin, roll.PredicateIntent) else "predicate",
                     pin.generation])
    elif isinstance(pin, WINDOW_INTENTS):
        width = candidate.width if candidate else pin.width
        args.extend(["roll", str(width)])
        matches = matches and width == pin.width
    args.extend([str(pin.threshold), str(cut), *map(str, pin.samples)])
    proc = subprocess.run(args, input=b"", env=env, capture_output=True, timeout=30, check=True)
    blocks = json.loads(proc.stdout)
    expected = [int(x < pin.threshold) for x in pin.samples]
    if (blocks["matched"] is not matches or
            blocks["pair_bits"] != expected or blocks["compact_bits"] != expected):
        raise ValueError("inconsistent_reference")
    if isinstance(pin, WINDOW_INTENTS):
        counts = [sum(expected[i:i + pin.width]) for i in range(len(expected) - pin.width + 1)]
        if blocks["counts"] != counts:
            raise ValueError("inconsistent_reference")
    return blocks


def run(args, stdin, env=None, preview=None):
    pin, offered, veto = requirement(args)
    pure = args[0] in PREDICATES
    candidate = reason = None
    if offered:
        try:
            candidate = predicate.proposal(pin, stdin) if pure else proposal(pin, stdin)
        except ValueError as error:
            reason = str(error)
    with (imports(COMMON + RV64) if env is None else nullcontext(env)) as local:
        blocks = checked_blocks(pin, candidate, local, pure=pure)
    review = None
    if pure:
        review = predicate.review(pin, candidate, blocks)
        if preview is not None:
            preview(review)
        if not predicate.exact(review, predicate.review(pin, candidate, blocks)):
            raise ValueError("inconsistent_review")
    elif isinstance(pin, fair_roll.Session):
        review = fair_roll.review(pin, candidate, blocks)
        if preview is not None:
            preview(review)
    if not blocks["matched"]:
        reason = "wrong_threshold"
        if not pure and isinstance(pin, WINDOW_INTENTS) and candidate.width != pin.width:
            reason = "over_budget" if candidate.width > pin.width else "wrong_width"
        candidate = None
    if isinstance(pin, roll.PredicateIntent) and candidate is not None:
        # Only after exact p1 admission may the caller's pinned policy run.
        candidate = roll.Extension(pin.threshold, pin.width)
    profile = {fair.Intent: fair, roll.Intent: roll, roll.PredicateIntent: roll, fair_roll.Intent: fair_roll,
               fair_roll.Session: fair_roll, schedule.Intent: schedule}[type(pin)]
    comparison = profile.compare(pin, blocks, candidate, veto, offered)
    if review is not None:
        comparison["review"] = review
    matched = (candidate is not None) if offered else None
    if isinstance(veto, schedule.FailedRetry):
        return dict(status="refused", reason="retry_failed", proposal_error=reason,
                    matched=matched, intent=asdict(pin), veto=veto.index, plan=None, **comparison)
    if veto is not None:
        candidate, reason = None, reason or "rollback"
    plan = dict(version="os1", generation=pin.generation, app="COUNT_LT",
                threshold=pin.threshold, block=blocks["original" if veto is not None else "compact"])
    if isinstance(pin, WINDOW_INTENTS):
        plan.update(policy="ROLL" if candidate else "DIRECT", width=pin.width)
        if profile is fair_roll:
            plan.update(scheduler="FAIR" if candidate else "FIXED", wait=pin.wait)
            if not candidate:
                plan.update(batch=fair.WAIT)
    elif profile is fair and candidate:
        plan.update(policy="FAIR", wait=fair.WAIT)
    else:
        plan.update(policy="COOP" if candidate else "FIXED",
                    batch=candidate.batch if candidate else pin.default)
    return dict(status="refused" if reason else "accepted", reason=reason,
                matched=matched, intent=asdict(pin), veto=veto, plan=plan, **comparison)


def launch(args, stdin, *, preview, env=None):
    """Emit the CLI result, including a planless refusal on failed checks."""
    try:
        report = run(args, stdin, env, preview)
    except (OSError, subprocess.SubprocessError, json.JSONDecodeError, KeyError):
        report = dict(status="refused", reason="reference_unavailable", plan=None)
    except ValueError as error:
        report = dict(status="refused", reason=str(error), plan=None)
    print(json.dumps(report, separators=(",", ":")))
    return 2 if report["plan"] is None else int(report["status"] == "refused")


def main():
    return launch(sys.argv[1:], sys.stdin.buffer,
                  preview=lambda data: print(json.dumps(data), file=sys.stderr, flush=True))


if __name__ == "__main__":
    sys.exit(main())
