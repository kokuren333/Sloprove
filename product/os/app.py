"""Local COUNT_LT development launcher. Only stdin can contain an offer."""

import json
import re
import subprocess
import sys
from contextlib import nullcontext
from dataclasses import asdict

from plan import COMMON, LEAN, RV64, imports
from schedule import Extension, Intent, compare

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
    generation, threshold, csv, batch, delay, ready, *flags = args
    if not re.fullmatch("[0-9a-f]{8}", generation):
        raise ValueError("invalid_generation")
    if len(csv) > 767 or not 1 <= len(ready) <= 64 or not re.fullmatch("[01]+", ready):
        raise ValueError("invalid_stream")
    fields = csv.split(",")
    if len(fields) != len(ready):
        raise ValueError("invalid_stream")
    samples = tuple(integer(s, -2147483648, 2147483647, "invalid_sample") for s in fields)
    pin = Intent(generation, integer(threshold, -64, 63, "unsupported_threshold"), samples,
                 integer(batch, 1, 8, "invalid_batch"), integer(delay, 1, 8, "invalid_delay"),
                 ready)
    offered = flags[:1] == ["--proposal"]
    if offered:
        flags = flags[1:]
    veto = None
    if len(flags) == 2 and flags[0] == "--veto":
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
    m = re.fullmatch(rb"os1:([0-9a-f]{8}):COUNT_LT:(0|-?[1-9][0-9]?):COOP:([1-9])\n?", data)
    if not m:
        raise ValueError("malformed_proposal")
    generation, threshold, batch = m.groups()
    if generation.decode() != pin.generation:
        raise ValueError("stale_generation")
    if not -64 <= int(threshold) <= 63:
        raise ValueError("unsupported_threshold")
    if int(batch) > pin.max_batch:
        raise ValueError("over_budget")
    return Extension(int(threshold), int(batch))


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
    comparison = compare(pin, blocks, candidate, veto, offered)
    matched = (candidate is not None) if offered else None
    if veto is not None:
        candidate, reason = None, reason or "rollback"
    plan = dict(version="os1", generation=pin.generation, app="COUNT_LT",
                threshold=pin.threshold, policy="COOP" if candidate else "FIXED",
                batch=candidate.batch if candidate else pin.default,
                block=blocks["original" if veto is not None else "compact"])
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
