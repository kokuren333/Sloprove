"""Internal window experiment. No extra v1 syntax, code or guest commands."""
from dataclasses import dataclass, replace
import hashlib
import os
import struct
import subprocess
from time import perf_counter_ns

from build import BLOCKS, LANE, ROOT, SNAPSHOT, boot, check, link, verify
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
    trace, published = [], []
    # Check every scheduled hint, including those past a terminal refusal.
    hints = [0] * len(row.offsets)
    if exp.mode == "synth":
        for i in range(1, len(hints)):
            hints[i] = exp.schedule[(i-1) % len(exp.schedule)]
    previous, gaps = None, 0
    for i, p in enumerate(row.offsets):
        if i == row.reset:
            previous = None
        delta = p - previous if previous is not None else 0
        if exp.mode in ("adjacent", "both") or exp.mode == "adaptive" and gaps < 2:
            allowed = (1,) if exp.mode == "adjacent" else (1, 2)
            hints[i] = delta if delta in allowed else 0
        d = hints[i] if delta == hints[i] else 0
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
    return hints, trace, published


def check_model(tmp, exp, packed):
    # Binary stdin carries the same bytes as the read-only linker input.
    # Expanded hints are inputs only for controls without a schedule.
    generated = exp.mode == "synth"
    args = []
    lines = [f"SCHEDULE {list(packed)} {list(exp.schedule)}"] if generated else []
    lines.append(f"BLOCKS {list(BLOCKS[0])} {list(BLOCKS[1])}")
    for row in exp.rows:
        hints, trace, published = expected(exp, row)
        fields = [row.values, row.offsets, (row.reset, row.fault, row.flips)]
        if generated:
            lines.append(f"HINTS {hints}")
        else:
            fields.append(hints)
        args.append("|".join(",".join(map(str, field)) for field in fields))
        lines.extend(" ".join(map(str, event)) for event in trace)
        refused = row.flips == 2
        seed = (ABSENT, ABSENT) if refused else (row.offsets[-1], published[-1])
        attempted = row.fault + 1 if refused else len(row.offsets)
        lines.append(f"STATE {published} {str(refused).lower()} {attempted} {seed[0]} {seed[1]}")
        for i in range(attempted, len(row.offsets)):
            lines.append(f"PENDING {row.offsets[i]} {hints[i]} {str(i == row.reset).lower()}")
    result = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", LANE / "RollReplay.lean",
         SOURCE, "synth" if generated else "control", *args],
        cwd=ROOT, input=packed, timeout=60, env=dict(os.environ, LEAN_PATH=str(tmp))
    ).decode("ascii")
    if result == "REFUSED\n":
        raise ValueError("Lean refused schedule")
    check(result.splitlines() == lines, "window model disagrees with full rescan")
    # Only attempt lines begin with a digit. Keep the actual Lean events
    # for direct comparison with the seven non-counter fields from QEMU.
    return tuple(tuple(map(int, line.split())) for line in result.splitlines() if line[0].isdigit())


def build_trial(tmp, exp):
    data = exp.fixtures()
    start = perf_counter_ns()
    events = check_model(tmp, exp, data.get("schedule", b""))
    model_ms = (perf_counter_ns() - start) // 1000000
    src = tmp / "windows.S"
    src.write_text(rolling_caller(exp.mode, len(exp.rows)))
    elf, size, reserved = link(tmp, src, dict(zip(("original", "compact"), BLOCKS)), data)
    return elf, exp.binding(elf), events, size, reserved, model_ms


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


def replay(exp, elf, binding, events):
    if exp.binding(elf) != binding:
        raise ValueError("stale window binding")
    try:
        output = boot(elf)  # also rehash the actual image before every boot
        status = 0
    except subprocess.CalledProcessError as err:
        if err.returncode != 1 or exp.rows[-1].flips != 2:
            raise
        output, status = err.output, err.returncode
    costs, actual = validate(exp, output, status)
    check(actual == events, "guest attempts disagree with Lean")
    return costs, actual


def schedule_audit(tmp, schedule):
    exp = Experiment("synth", (TRAIN,), schedule)
    packed = exp.fixtures()["schedule"]
    check(packed == bytes.fromhex("03 01 02 00 00"), "unexpected schedule bytes")
    # Exercise the binary decoder itself, bypassing Python packing for
    # these malformed fixtures only. None may proceed to the linker.
    malformed = (bytes(5), bytes([5, 1, 2, 0, 0]), bytes([4, 1, 2, 0, 3]),
                 bytes([3, 1, 2, 0, 1]), packed[:-1], packed + b"\0")
    for bad in malformed:
        try:
            check_model(tmp, exp, bad)
        except ValueError as err:
            check(str(err) == "Lean refused schedule", "unexpected schedule refusal")
        else:
            raise RuntimeError("accepted malformed schedule")
    elf, key, events, size, reserved, model_ms = build_trial(tmp, exp)
    costs, records = replay(exp, elf, key, events)
    used = [r[1] for r in records[1:]]
    check(used == [1, 2, 0, 1, 2, 0], "wrong periodic dispatch")
    print("window schedule", packed.hex(" "), "transitions", used, "Lean refusals",
          len(malformed), "audit instructions", sum(costs), "image", size, "reserved", reserved,
          "model ms", model_ms)


def recovery(tmp, schedule):
    clean = Experiment("synth", (EXAMPLE,), schedule)
    elf, binding, clean_events, _, _, _ = build_trial(tmp, clean)
    elf = replace(elf, path=elf.path.rename(tmp / "rolling-clean.elf"))
    before = replay(clean, elf, binding, clean_events)
    check([r[-1] for r in before[1]] == [4, 3, 4] and
          [r[1] for r in before[1]] == [0, 1, 2], "wrong example")
    # Replace only the unused third transition in a copy of the checked
    # ELF. The substitute is canonical and would give the same clean trace.
    substitute = replace(clean, schedule=bytes([1, 2, 1]))
    original = clean.fixtures()
    needle = original["rows"] + original["schedule"]
    blob = elf.path.read_bytes()
    check(blob.count(needle) == 1, "expected one rolling fixture")
    changed = tmp / "substitute.elf"
    changed.write_bytes(blob.replace(needle, original["rows"] + substitute.fixtures()["schedule"]))
    try:
        verify(replace(elf, path=changed), None)
    except ValueError as err:
        check(str(err) == "artifact or checked request changed", "unexpected ELF refusal")
    else:
        raise RuntimeError("accepted substituted ELF schedule")
    invalid = [replace(clean, schedule=s) for s in
               (b"", bytes([3]), bytes(5), bytes([2, 1, 0]))]
    invalid += [substitute, replace(clean, policy=2), replace(clean, policy=True)]
    invalid += [replace(clean, rows=(replace(EXAMPLE, **change),)) for change in (
        dict(offsets=(0, 4)), dict(offsets=(0,)*9), dict(values=(MAX_I64+1,)*11),
        dict(fault=1), dict(reset=2), dict(fault=1, flips=2), dict(offsets=(0, 2, 3)))]
    for update in invalid:
        try:
            replay(update, elf, binding, clean_events)
        except ValueError:
            continue
        raise RuntimeError("accepted invalid or unbound schedule")
    for label, row, attempts, published in (
            ("single", replace(EXAMPLE, fault=1, flips=1), 3, [4, 3, 4]),
            ("compound", replace(EXAMPLE, fault=1, flips=2), 2, [4]),
            ("first", replace(EXAMPLE, fault=0, flips=2, reset=2), 1, []),
            ("last", replace(EXAMPLE, fault=2, flips=2), 3, [4, 3]),
            ("reset", replace(EXAMPLE, reset=2), 3, [4, 3, 4])):
        exp = replace(clean, rows=(row,))
        image, key, events, size, reserved, _ = build_trial(tmp, exp)
        result = replay(exp, image, key, events)
        check(result == replay(exp, image, key, events), "unstable window recovery")
        pub = [r[-1] for r in result[1] if r[-1] != ABSENT]
        check(pub == published and len(events) == attempts, "wrong prefix or stop")
        print("window", label, "published", pub, "attempted", len(events), "pending starts",
              row.offsets[attempts:], "trace", result[1], "image", size, "reserved", reserved)
    check(replay(clean, elf, binding, clean_events) == before, "prior windows changed")
    print("window clean binding", binding, "refused updates", len(invalid),
          "and substituted ELF, replay unchanged")


def benchmark(tmp):
    start = perf_counter_ns()
    training = Experiment("full", (TRAIN,))
    elf, key, events, train_size, train_ram, train_model_ms = build_trial(tmp, training)
    profile = replay(training, elf, key, events)
    check(profile == replay(training, elf, key, events), "window profile unstable")
    observed = tuple(r[0] for r in profile[1])
    schedule = synthesize(observed)
    check(schedule == bytes([1, 2, 0]) and synthesize((0, 2, 3, 5, 6)) == bytes([2, 1])
          and synthesize((0, 1, 3)) == bytes([0]), "schedule inference")
    train_cost = sum(profile[0])
    setup = perf_counter_ns() - start
    print("window offsets", observed, "synthesized", list(schedule), "profile instructions",
          train_cost, "image", train_size, "reserved", train_ram, "host ms", setup//1000000,
          "model ms", train_model_ms)
    schedule_audit(tmp, schedule)
    recovery(tmp, schedule)
    measurements = {}
    for mode in MODES:
        generated = mode == "synth"
        exp = Experiment(mode, HELD, schedule if generated else b"")
        samples, elapsed, checks = [], [], []
        for _ in range(2):
            start = perf_counter_ns()
            elf, key, events, size, reserved, model_ms = build_trial(tmp, exp)
            costs, _ = replay(exp, elf, key, events)
            elapsed.append(perf_counter_ns() - start + (setup if generated else 0))
            checks.append(model_ms)
            if generated:
                size, reserved = max(size, train_size), max(reserved, train_ram)
            samples.append((size, reserved, sum(costs) + (train_cost if generated else 0), *costs))
        stable = samples[0] == samples[1]
        measurements[mode] = (samples[0], tuple(elapsed)) if stable else None
        print("window", mode, "peak image reserved total", *samples[0][:3],
              "rows", [sum(costs[i:i+8]) for i in range(0, 32, 8)],
              "host ms", [t//1000000 for t in elapsed], "held model ms", checks,
              "stable", stable, "binding", key)
    return measurements
