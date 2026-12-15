"""Local COUNT_LT development launcher. Only stdin can contain an offer."""

import json
import re
import subprocess
import sys
from contextlib import nullcontext
from dataclasses import asdict

import fair
import schedule
from plan import COMMON, LEAN, RV64, imports

STREAM = [*LEAN, "--run", "product/os/Stream.lean"]
MAX_OFFER = 33
INTEGER = r"(?:0|-?[1-9][0-9]*)"


def integer(s, lo, hi, reason):
    if len(s) <= 11 and re.fullmatch(INTEGER, s) and lo <= int(s) <= hi:
        return int(s)
    raise ValueError(reason)


def requirement(args):
    if len(args) < 6:
        raise ValueError("usage")
    staged = args[0] == "fair"
    if staged:
        _, generation, threshold, csv, arrivals, controls, *flags = args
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
    if staged:
        pin = fair.requirement(generation, cut, samples, arrivals, controls)
    else:
        if len(fields) != len(ready) or not re.fullmatch("[01]+", ready):
            raise ValueError("invalid_stream")
        pin = schedule.Intent(generation, cut, samples, integer(batch, 1, 8, "invalid_batch"),
                              integer(delay, 1, 8, "invalid_delay"), ready)
    offered = flags[:1] == ["--proposal"]
    if offered:
        flags = flags[1:]
    veto = None
    if len(flags) == 2 and flags[0] == "--veto":
        if staged:
            if not re.fullmatch("[AB]:(0|[1-9][0-9]?)", flags[1]):
                raise ValueError("invalid_veto")
            veto = (flags[1][0], integer(flags[1][2:], 0, len(samples) - 1, "invalid_veto"))
        else:
            veto = integer(flags[1], 0, len(samples) - 1, "invalid_veto")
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
    staged = isinstance(pin, fair.Intent)
    policy = b"FAIR" if staged else b"COOP"
    m = re.fullmatch(rb"os1:([0-9a-f]{8}):COUNT_LT:(0|-?[1-9][0-9]?):"
                     + policy + rb":([1-9])\n?", data)
    if not m:
        raise ValueError("malformed_proposal")
    generation, threshold, value = m.groups()
    if generation.decode() != pin.generation:
        raise ValueError("stale_generation")
    if not -64 <= int(threshold) <= 63:
        raise ValueError("unsupported_threshold")
    if staged:
        if int(value) != fair.WAIT:
            raise ValueError("over_budget" if int(value) > fair.WAIT else "unsupported_policy")
        return fair.Extension(int(threshold), int(value))
    if int(value) > pin.max_batch:
        raise ValueError("over_budget")
    return schedule.Extension(int(threshold), int(value))


def checked_blocks(pin, candidate, env):
    cut = candidate.threshold if candidate else pin.threshold
    args = [*STREAM, str(pin.threshold), str(cut), *map(str, pin.samples)]
    proc = subprocess.run(args, input=b"", env=env, capture_output=True, timeout=30, check=True)
    blocks = json.loads(proc.stdout)
    expected = [int(x < pin.threshold) for x in pin.samples]
    if (blocks["matched"] is not (cut == pin.threshold) or
            blocks["pair_bits"] != expected or blocks["compact_bits"] != expected):
        raise ValueError("inconsistent_reference")
    return blocks


def run(args, stdin, env=None):
    pin, offered, veto = requirement(args)
    candidate = reason = None
    if offered:
        try:
            candidate = proposal(pin, stdin)
        except ValueError as error:
            reason = str(error)
    with (imports(COMMON + RV64) if env is None else nullcontext(env)) as local:
        blocks = checked_blocks(pin, candidate, local)
    if not blocks["matched"]:
        candidate, reason = None, "wrong_threshold"
    staged = isinstance(pin, fair.Intent)
    scheduler = fair if staged else schedule
    comparison = scheduler.compare(pin, blocks, candidate, veto, offered)
    matched = (candidate is not None) if offered else None
    if veto is not None:
        candidate, reason = None, reason or "rollback"
    plan = dict(version="os1", generation=pin.generation, app="COUNT_LT",
                threshold=pin.threshold, block=blocks["original" if veto is not None else "compact"])
    if staged and candidate:
        plan.update(policy="FAIR", wait=fair.WAIT)
    else:
        plan.update(policy="COOP" if candidate else "FIXED",
                    batch=candidate.batch if candidate else pin.default)
    return dict(status="refused" if reason else "accepted", reason=reason,
                matched=matched, intent=asdict(pin), veto=veto, plan=plan, **comparison)


def main():
    try:
        report = run(sys.argv[1:], sys.stdin.buffer)
    except (OSError, subprocess.SubprocessError, json.JSONDecodeError, KeyError):
        report = dict(status="refused", reason="reference_unavailable", plan=None)
    except ValueError as error:
        report = dict(status="refused", reason=str(error), plan=None)
    print(json.dumps(report, separators=(",", ":")))
    return 2 if report["plan"] is None else int(report["status"] == "refused")


if __name__ == "__main__":
    sys.exit(main())
