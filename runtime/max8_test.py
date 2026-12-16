"""Independent public-trace oracle and JSON reporting for the Max8 replay."""
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

VARIANTS = ("reference", "cached", "causal")
PROFILES = {0: "stride1", -1: "stride8", 1: "alternating",
            8: "block8", 64: "block64", 512: "block512"}
EVENTS = ("full", "cold", "expired", "changed", "hit", "switches", "digest32")
VALUES = [6, 7, 8, 0, -1, 5, 2, 3, 4, 1, 0, 9, 8, 7, 6, 5, 4, 3, 2, 1]
STARTS = [0, 1, 3, 11, 12]


def oracle(mode, block):
    """Materialize the logical stream. Determine hits from prior argmax alone
    because the six performance inputs are immutable."""
    period = [(j*j + 17*j + 3) % 53 - 26 for j in range(256)]
    stream = [period[i % 256] for i in range(8200)]
    starts = [0]
    for i in range(1024):
        jump = block < 0 or (block > 0 and i // block % 2)
        starts.append(starts[-1] + (8 if jump else 1))
    counts = [0] * 5
    switches = digest = 0
    previous = None
    for i, start in enumerate(starts):
        cache = mode == "cached" or (mode == "causal" and i >= 2 and
                                     starts[i-1] - starts[i-2] == 1)
        if i and cache != (previous is not None):
            switches += 1
        if not cache:
            path = 1
        elif previous is None:
            path = 2
        elif previous < start:
            path = 3
        else:
            path = 5
        counts[path-1] += 1
        best, index = max((stream[j], j) for j in range(start, start + 8))
        previous = index if cache else None
        digest = ((digest * 31 + best) * 31 + path) & 0xffffffff
    return counts + [switches, digest]


def version(tool):
    raw = sp.check_output([tool, "--version"], text=True, stdin=sp.DEVNULL, timeout=12)
    return re.search(r"\d+\.\d+\.\d+", raw.splitlines()[0])[0]


def reports(output, *, image_bytes=None, reserved_bytes=None):
    guest = image_bytes is not None
    lines = iter(output.splitlines())
    target = "RV64IM Zicsr QEMU virt TCG icount 0" if guest else "host"
    versions = {"clang": version(os.environ.get("RVCC", "clang-21"))}
    if guest:
        versions.update(qemu=version("qemu-system-riscv64"), lld=version("ld.lld"))
    rows = []
    costs = {}
    for m, variant in enumerate(VARIANTS):
        common = dict(schema="sloprove-bench-v1", workload="max8-v1", variant=variant,
                      status="fixture", correct=True, target=target, versions=versions,
                      boundary="C differential tests only", policy_version=1,
                      split="public", compiler_optimization="-Os")
        maxima = [max(VALUES[a:a+8]) for a in STARTS]
        if maxima != [8, 8, 5, 9, 8] or next(lines).split() != [
                "fixture", str(m), *map(str, maxima)]:
            raise RuntimeError("wrong max8 fixture")
        rows.append(dict(common, profile="shared", stream=VALUES, starts=STARTS,
                         maxima=maxima, metrics={}))
        for block, name in PROFILES.items():
            *fields, checked, retired = next(lines).split()
            expected = oracle(variant, block)
            if fields != ["trace", str(m), str(block+1), *map(str, expected)]:
                raise RuntimeError(f"wrong max8 results or decisions for {variant} {name}")
            if any(not n.isdecimal() or (int(n) > 0) != guest for n in (checked, retired)):
                raise RuntimeError("invalid max8 counter")
            row = dict(common, profile=name, metrics={}, events=dict(zip(EVENTS, expected)),
                       inputs=dict(windows=1025, start=0, strides=[1] if block == 0 else
                                   [8] if block < 0 else [1, 8], block=max(0, block),
                                   stream="j=i%256, x[i]=(j*j+17*j+3)%53-26"))
            if guest:
                costs[variant, name] = int(retired)
                row["metrics"] = {"guest_instructions": int(retired),
                                  "checked_replay_guest_instructions": int(checked)}
                row.update(status="measured",
                           interval="cold reset through ordered digest store",
                           guest_image_bytes=image_bytes, guest_reserved_bytes=reserved_bytes)
            rows.append(row)
    if list(lines) != ["max8 PASS"]:
        raise RuntimeError("incomplete max8 replay")
    if guest:
        for row in rows:
            name = row["profile"]
            if name == "shared":
                continue
            best = min(VARIANTS[:2], key=lambda v: costs[v, name])
            row["best_fixed"] = best
            row["metrics"]["minus_best_fixed_guest_instructions"] = (
                costs[row["variant"], name] - costs[best, name])
    return rows


def host():
    with tempfile.TemporaryDirectory(dir="runtime") as tmp:
        exe = Path(tmp) / "max8"
        sp.run([os.environ.get("RVCC", "clang-21"), "-std=c11", "-Os", "-Wall",
                "-Wextra", "-Werror", "runtime/max8_replay.c", "-o", exe],
               stdin=sp.DEVNULL, timeout=60, check=True)
        return reports(sp.check_output([exe], stdin=sp.DEVNULL, text=True, timeout=12))


def publish(rows):
    for row in rows:
        print(json.dumps(row, separators=(",", ":")))


if __name__ == "__main__":
    os.environ.pop("SLOPROVE_POLICY", None)
    publish(host())
