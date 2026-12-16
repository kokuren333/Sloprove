"""Independent signed-window oracle and JSON reporting for the Max8 replay."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from random import Random
import re
import struct
import subprocess as sp
import tempfile

VARIANTS = ("reference", "cached", "causal")
PROFILES = {0: "stride1", -1: "stride8", 1: "alternating",
            8: "block8", 64: "block64", 512: "block512"}
EVENTS = ("full", "cold", "expired", "changed", "hit", "switches", "digest32")
VALUES = [6, 7, 8, 0, -1, 5, 2, 3, 4, 1, 0, 9, 8, 7, 6, 5, 4, 3, 2, 1]
STARTS = [0, 1, 3, 11, 12]


def samples(seed):
    if not seed:
        period = [(j*j + 17*j + 3) % 53 - 26 for j in range(256)]
        return [period[i % 256] for i in range(8200)]
    stream = []
    for _ in range(8200):
        seed ^= (seed << 13) & 0xffffffff
        seed ^= seed >> 17
        seed ^= (seed << 5) & 0xffffffff
        stream.append((seed >> 1) - 2**30)
    return stream


def oracle(mode, block, seed):
    """Edit absolute positions in a full stream, compare immutable snapshots."""
    stream = samples(seed)
    starts = [0]
    for i in range(1024):
        jump = block < 0 or (block > 0 and i // block % 2)
        starts.append(starts[-1] + (8 if jump else 1))
    counts = [0] * 5
    switches = digest = edits = unchanged = input32 = 0
    inputs = sha256()
    previous = None
    for i, start in enumerate(starts):
        step = start - starts[i-1] if i else 8
        if seed and step == 1 and i % 5 == 0:
            before = max(stream[start:start+8])
            j = start + i % 7
            low, high = -(2**31), 2**31 - 1
            edit = high if i % 2 else low
            if stream[j] == edit:
                edit = low if edit == high else high
            stream[j] = edit
            edits += 1
            unchanged += before == max(stream[start:start+8])
        window = tuple(stream[start:start+8])
        inputs.update(struct.pack("<9i", start, *window))
        for word in (start, *window):
            input32 = (input32 * 31 + word) & 0xffffffff
        cache = mode == "cached" or (mode == "causal" and i >= 2 and
                                     starts[i-1] - starts[i-2] == 1)
        if i and cache != (previous is not None):
            switches += 1
        if not cache:
            path = 1
        elif previous is None:
            path = 2
        elif previous[0] < start:
            path = 3
        elif previous[1][step:] != window[:8-step]:
            path = 4
        else:
            path = 5
        counts[path-1] += 1
        best, index = max((v, j) for j, v in enumerate(window, start))
        previous = (index, window) if cache else None
        digest = ((digest * 31 + best) * 31 + path) & 0xffffffff
    metadata = dict(windows=len(starts), start=0, strides=[1] if block == 0 else
                    [8] if block < 0 else [1, 8], block=max(0, block),
                    digest32=input32, sha256=inputs.hexdigest(),
                    stream="j=i%256, x[i]=(j*j+17*j+3)%53-26")
    if seed:
        metadata.update(stream="xorshift32 13 17 5, upper 31 bits minus 2^30",
                        seed=seed, edits=edits, edits_preserving_max=unchanged)
    return counts + [switches, digest], metadata


def version(tool):
    raw = sp.check_output([tool, "--version"], text=True, stdin=sp.DEVNULL, timeout=12)
    return re.search(r"\d+\.\d+\.\d+", raw.splitlines()[0])[0]


def reports(output, *, image_bytes=None, reserved_bytes=None):
    guest = image_bytes is not None
    lines = iter(output.splitlines())
    target = "RV64IM Zicsr QEMU virt TCG icount 0" if guest else "host"
    versions = {"clang": version(os.environ.get("RVCC", "clang-21")),
                "python": platform.python_version()}
    if guest:
        versions.update(qemu=version("qemu-system-riscv64"), lld=version("ld.lld"))
    rows = []
    costs = {}
    coverage = json.loads(Path(__file__).with_name("coverage.json").read_text())
    holdout = coverage["max8_replay"]["holdout"]
    rng = Random(20261216)
    seeds = {b: int(rng.random() * 2**32) for b in PROFILES}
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
        for split in ("public", holdout["split"]):
            for block, name in PROFILES.items():
                seed = 0 if split == "public" else seeds[block]
                expected, inputs = oracle(variant, block, seed)
                if seed:
                    if inputs["sha256"] != holdout["sha256"][name]:
                        raise RuntimeError(f"changed holdout inputs for {name}")
                    inputs.update(edit_rule=holdout["edit"], sha256_encoding=holdout["sha256_encoding"])
                *fields, checked, retired = next(lines).split()
                if fields != ["trace", str(m), str(block+1), str(seed),
                              str(inputs["digest32"]), *map(str, expected)]:
                    raise RuntimeError(f"wrong max8 inputs, results or decisions for "
                                       f"{split} {variant} {name}")
                if any(not n.isdecimal() or (int(n) > 0) != guest for n in (checked, retired)):
                    raise RuntimeError("invalid max8 counter")
                row = dict(common, split=split, profile=name, metrics={}, inputs=inputs,
                           events=dict(zip(EVENTS, expected)))
                if guest:
                    costs[split, variant, name] = int(retired)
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
            split = row["split"]
            best = min(VARIANTS[:2], key=lambda v: costs[split, v, name])
            row["best_fixed"] = best
            row["metrics"]["minus_best_fixed_guest_instructions"] = (
                costs[split, row["variant"], name] - costs[split, best, name])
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
