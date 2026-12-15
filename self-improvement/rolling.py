"""Internal window experiment. No extra v1 syntax, code or guest commands."""
from dataclasses import dataclass, replace
import hashlib
import os
import struct
import subprocess
from time import perf_counter_ns

from build import BLOCKS, LANE, SNAPSHOT, boot, check, command, link
from plan import MAX_I64, MIN_I64, SOURCE
from roll_guest import MODES, ROW_BYTES, rolling_caller

ABSENT = 99


@dataclass(frozen=True)
class Row:
    values: tuple
    offsets: tuple
    reset: int = ABSENT
    fault: int = ABSENT
    flips: int = 0

    def pack(self):
        n, k = len(self.values), len(self.offsets)
        if (not 8 <= n <= 64 or not 1 <= k <= 8 or
                any(type(x) is not int or not MIN_I64 <= x <= MAX_I64 for x in self.values) or
                any(type(p) is not int or not 0 <= p <= n-8 for p in self.offsets) or
                any(type(x) is not int for x in (self.reset, self.fault, self.flips)) or
                self.reset != ABSENT and not 0 <= self.reset < k or
                self.flips not in (0, 1, 2) or
                not (0 <= self.fault < k if self.flips else self.fault == ABSENT)):
            raise ValueError("invalid window fixture")
        return struct.pack("<5B3x8s64q", n, k, self.reset, self.fault, self.flips,
                           bytes(self.offsets), *self.values, *([0]*(64-n)))


EXAMPLE = Row((6, 7, 6, 7, 6, 7, 6, 7, 7, 6, 6), (0, 1, 3))
TRAIN = Row(tuple(range(-7, 26)), (0, 1, 3, 11, 12, 14, 23))
# Freeze these workloads before training. All include a private fault on
# window five. A reverse move and a repeated position must both rescan.
VALUES = (MIN_I64, MAX_I64, 6, 7, -1, 8, 5, 9, 4, 10, 3, 11, 12, 2, 1, 0) * 4
HELD = tuple(Row(VALUES, offsets, fault=4, flips=1) for offsets in (
    (0, 1, 2, 3, 4, 5, 6, 7),
    (1, 3, 5, 7, 9, 11, 13, 15),
    (2, 3, 5, 16, 17, 19, 28, 29),
    (0, 8, 16, 24, 24, 40, 56, 48),
))


def synthesize(offsets):
    # Infer the shortest repeated sequence of edge operations with at
    # least two observations of each phase. Gaps are always full rescans.
    if not 3 <= len(offsets) <= 8:
        raise ValueError("insufficient or excessive training")
    steps = [b-a if b-a in (1, 2) else 0 for a, b in zip(offsets, offsets[1:])]
    for period in range(1, len(steps)//2 + 1):
        if all(d == steps[i % period] for i, d in enumerate(steps)):
            return bytes(steps[:period])
    return bytes([0])


@dataclass(frozen=True)
class Experiment:
    mode: str
    rows: tuple
    schedule: bytes = b""
    policy: int = 1

    def fixtures(self):
        if (type(self.policy) is not int or self.policy != 1 or self.mode not in MODES or
                type(self.schedule) is not bytes or not 1 <= len(self.rows) <= 4 or
                (self.mode == "synth") != bool(self.schedule) or
                len(self.schedule) > 4 or any(x > 2 for x in self.schedule) or
                any(r.flips == 2 for r in self.rows[:-1])):
            raise ValueError("unsupported rolling request")
        data = {"rows": b"".join(row.pack() for row in self.rows)}
        check(len(data["rows"]) == len(self.rows)*ROW_BYTES, "bad layout")
        if self.schedule:
            data["schedule"] = struct.pack("<B4s", len(self.schedule), self.schedule)
        return data

    def binding(self, elf):
        fixed = (f"{SNAPSHOT}|roll{self.policy}|{SOURCE}|count_lt|7|8|dead|2|"
                 f"{self.mode}|{len(self.rows)}|{elf.sha256}|").encode("ascii")
        return hashlib.sha256(fixed + b"".join(self.fixtures().values())).hexdigest()


def expected(exp, row):
    # Full signed rescan at every position, independent of the dispatcher.
    hints, trace, published = [], [], []
    previous, gaps = None, 0
    for i, p in enumerate(row.offsets):
        if i == row.reset:
            previous = None
        delta = p - previous if previous is not None else 0
        if exp.mode == "synth" and i:
            hint = exp.schedule[(i-1) % len(exp.schedule)]
        elif exp.mode == "full" or exp.mode == "adaptive" and gaps >= 2:
            hint = 0
        else:
            hint = delta if delta in ((1,) if exp.mode == "adjacent" else (1, 2)) else 0
        hints.append(hint)
        d = hint if delta == hint else 0
        gaps = 0 if d else gaps + int(previous is not None)
        previous = p
        n = sum(x < 7 for x in row.values[p:p+8])
        fault = i == row.fault
        failed = fault and row.flips == 2
        trace.append((p, d, n, n ^ int(fault), n if fault else ABSENT,
                      n ^ int(failed) if fault else ABSENT, ABSENT if failed else n))
        if failed:
            break
        published.append(n)
    # A terminal refusal stops the Lean driver before any padded hint.
    hints.extend([0]*(len(row.offsets)-len(hints)))
    return hints, trace, published


def build_trial(tmp, exp):
    data = exp.fixtures()
    args = []
    lines = [f"BLOCKS {list(BLOCKS[0])} {list(BLOCKS[1])}"]
    for row in exp.rows:
        hints, trace, published = expected(exp, row)
        args.append("|".join(",".join(map(str, field)) for field in
                             (row.values, row.offsets, hints, (row.reset, row.fault, row.flips))))
        lines.extend(" ".join(map(str, (*r[:4], r[5]))) for r in trace)
        lines.append(f"{published} {str(row.flips == 2).lower()}")
    result = command("lean", "-DwarningAsError=true", "--run", LANE / "RollReplay.lean",
                     SOURCE, *args, env=dict(os.environ, LEAN_PATH=str(tmp)))
    check(result.splitlines() == lines, "window model disagrees with full rescan")
    src = tmp / "windows.S"
    src.write_text(rolling_caller(exp.mode, len(exp.rows)))
    elf, size, reserved = link(tmp, src, dict(zip(("original", "compact"), BLOCKS)), data)
    return elf, exp.binding(elf), size, reserved


def validate(exp, output, status):
    lines = output.splitlines()
    check(len(lines) == len(exp.rows) and status == int(exp.rows[-1].flips == 2),
          "missing window report or wrong exit")
    costs, records = [], []
    for row, line in zip(exp.rows, lines):
        _, trace, published = expected(exp, row)
        commits, retries, *fields = map(int, line.split())
        check((commits, retries, len(fields)) ==
              (len(published), int(row.flips > 0), len(trace)*8), "publication or retry mismatch")
        for i, event in enumerate(trace):
            *actual, cost = fields[i*8:i*8+8]
            check(tuple(actual) == event and cost > 0, "private or public window mismatch")
            costs.append(cost)
            records.append(tuple(actual))
    return tuple(costs), tuple(records)


def replay(exp, elf, binding):
    if exp.binding(elf) != binding:
        raise ValueError("stale window binding")
    try:
        output = boot(elf)  # also rehash the actual image before every boot
        status = 0
    except subprocess.CalledProcessError as err:
        if err.returncode != 1 or exp.rows[-1].flips != 2:
            raise
        output, status = err.output, err.returncode
    return validate(exp, output, status)


def recovery(tmp, schedule):
    clean = Experiment("synth", (EXAMPLE,), schedule)
    elf, binding, _, _ = build_trial(tmp, clean)
    elf = replace(elf, path=elf.path.rename(tmp / "rolling-clean.elf"))
    before = replay(clean, elf, binding)
    check([r[-1] for r in before[1]] == [4, 3, 4] and
          [r[1] for r in before[1]] == [0, 1, 2], "wrong example")
    invalid = [replace(clean, schedule=s) for s in
               (b"", bytes([3]), bytes(5), bytes([2, 1, 0]))]
    invalid += [replace(clean, policy=2), replace(clean, policy=True)]
    invalid += [replace(clean, rows=(replace(EXAMPLE, **change),)) for change in (
        dict(offsets=(0, 4)), dict(offsets=(0,)*9), dict(values=(MAX_I64+1,)*11),
        dict(fault=1), dict(reset=2), dict(fault=1, flips=2), dict(offsets=(0, 2, 3)))]
    for update in invalid:
        try:
            replay(update, elf, binding)
        except ValueError:
            continue
        raise RuntimeError("accepted invalid or unbound schedule")
    for label, row in (("single", replace(EXAMPLE, fault=1, flips=1)),
                       ("compound", replace(EXAMPLE, fault=1, flips=2)),
                       ("reset", replace(EXAMPLE, reset=2))):
        exp = replace(clean, rows=(row,))
        image, key, size, reserved = build_trial(tmp, exp)
        result = replay(exp, image, key)
        check(result == replay(exp, image, key), "unstable window recovery")
        pub = [r[-1] for r in result[1] if r[-1] != ABSENT]
        check(pub == ([4] if label == "compound" else [4, 3, 4]), "wrong prefix")
        print("window", label, "published", pub, "trace", result[1], "image", size,
              "reserved", reserved)
    check(replay(clean, elf, binding) == before, "prior windows changed")
    print("window clean binding", binding, "refused updates", len(invalid), "replay unchanged")


def benchmark(tmp):
    start = perf_counter_ns()
    training = Experiment("full", (TRAIN,))
    elf, key, train_size, train_ram = build_trial(tmp, training)
    profile = replay(training, elf, key)
    check(profile == replay(training, elf, key), "window profile unstable")
    observed = tuple(r[0] for r in profile[1])
    schedule = synthesize(observed)
    check(schedule == bytes([1, 2, 0]) and synthesize((0, 2, 3, 5, 6)) == bytes([2, 1])
          and synthesize((0, 1, 3)) == bytes([0]), "schedule inference")
    train_cost = sum(profile[0])
    setup = perf_counter_ns() - start
    print("window offsets", observed, "synthesized", list(schedule), "profile instructions",
          train_cost, "image", train_size, "reserved", train_ram, "host ms", setup//1000000)
    recovery(tmp, schedule)
    measurements = {}
    for mode in MODES:
        generated = mode == "synth"
        exp = Experiment(mode, HELD, schedule if generated else b"")
        samples, elapsed = [], []
        for _ in range(2):
            start = perf_counter_ns()
            elf, key, size, reserved = build_trial(tmp, exp)
            costs, _ = replay(exp, elf, key)
            elapsed.append(perf_counter_ns() - start + (setup if generated else 0))
            if generated:
                size, reserved = max(size, train_size), max(reserved, train_ram)
            samples.append((size, reserved, sum(costs) + (train_cost if generated else 0), *costs))
        stable = samples[0] == samples[1]
        measurements[mode] = (samples[0], tuple(elapsed)) if stable else None
        print("window", mode, "peak image reserved total", *samples[0][:3],
              "rows", [sum(costs[i:i+8]) for i in range(0, 32, 8)],
              "host ms", [t//1000000 for t in elapsed], "stable", stable, "binding", key)
    return measurements
