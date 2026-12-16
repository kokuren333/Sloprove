"""Offline Sloprove COUNT_LT 7 demonstration. See EVIDENCE.md for boundaries."""
import argparse
from dataclasses import dataclass, replace
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import perf_counter_ns

import max8_checks
import rolling
import wasm_checks
from build import (BLOCKS, LANE, REPEATED, ROOT, SNAPSHOT, Trial, boot, check,
                   hit_masks, image, prove, replay_model, verify)
from plan import MAX_I64, MIN_I64, SOURCE, bounded_source, envelope, parse, stream, synthesize

TRAIN = ((-8, 8, 3), (7, 4, 2, 5, 6), (11, 8, 9, 7, -6, 0, 1, 2))
SAMPLE = (MIN_I64, 6, 7, MAX_I64)
HELD_OUT = (SAMPLE, tuple(range(-2, 15)),
            tuple((i * 37) % 97 - 42 for i in range(64)))
# Independent diagnostic panel. Include keys whose low 32 bits alias
# across the threshold, and one row with every possible warm hit.
REUSE_ROWS = (REPEATED, (6, 7) * 3,
              (MIN_I64, MIN_I64, 0, MAX_I64, -1, -1, MAX_I64, MAX_I64),
              (6,) * 64)
BASES = ("reference", "compact", "hot")
BAD = b'{"v":1,"task":"count_lt","threshold":8,"plan":["compact"]}'


def admit_plan(data):
    return parse(data, live=False, fuel=2)


def controls():
    good = envelope([1])
    invalid = [BAD, good.replace(b'"v":1', b'"v":1,"v":1'),
               good.replace(b'"v":1', b'"v":2'), good.replace(b'7', b'7.0'),
               good.replace(b':1', b':true'), good.replace(b'count_lt', b'count_le'),
               good.replace(b'compact', b'other'), good.replace(b'"compact"', b'{}'),
               good[:-1] + b',"eligible":true}', good[:-1] + b',"probe":"compound"}',
               good[:-1], good + good, b'\xff',
               b'[]', envelope([]), envelope([1] * 9), b'x' * 513,
               good.replace(b'["compact"]', b'['*180 + b'"compact"' + b']'*180)]
    for data, live, fuel in ([(bad, False, 2) for bad in invalid] +
                             [(good, True, 2), (good, False, 1)]):
        try:
            parse(data, live=live, fuel=fuel)
        except ValueError:
            continue
        raise RuntimeError("accepted negative control")
    check(admit_plan(envelope([0, 1] * 4)) == bytes([0, 1] * 4), "period eight")
    check(synthesize([2, 1] + [0]*6) != synthesize([2, 2] + [0]*6), "ignored profile")
    base = Measurement((100, 100), (30, 31))
    check(dominates(Measurement((99, 100), (25, 26)), base), "strict improvement refused")
    for trial in (Measurement((98, 101), (25, 26)), Measurement((99, 99), (29, 30)),
                  Measurement((100, 100), (25, 26))):
        check(not dominates(trial, base), "regression, overlap or tie accepted")
    for cut, xs in (("8", ["0"]), ("7", []), ("7", ["7"]*65),
                    ("7", [str(MAX_I64 + 1)]), ("7", [str(MIN_I64 - 1)]), ("7", ["1.5"])):
        try:
            stream(cut, xs)
        except ValueError:
            continue
        raise RuntimeError("invalid requirement accepted")
    print("rejected", BAD.decode(), "and", len(invalid) + 1, "other proposal/context controls")
    memo = Trial("memo", (REPEATED,), audit=True, probe="single")
    for invalid_trial in (replace(memo, plan=good), replace(memo, live=True),
                          replace(memo, fuel=1), replace(memo, rows=(SAMPLE,)),
                          replace(memo, audit=False), replace(memo, runs=1)):
        try:
            invalid_trial.slots()
        except ValueError:
            continue
        raise RuntimeError("invalid memo fixture accepted")
    try:
        admit_plan(good.replace(b"compact", b"memo"))
    except ValueError:
        pass
    else:
        raise RuntimeError("memo exposed as a v1 symbol")
    for source in ("1:i64:bool:x<07", "1:i32:bool:x<7", "1:i64:int:x<7",
                   "2:i64:bool:x<7", "1:i64:bool:y<7", SOURCE + "\n", "("*513,
                   "1:i64:bool:io()", "1:i64:bool:x<７"):
        try:
            bounded_source(source)
        except ValueError:
            continue
        raise RuntimeError("accepted unsupported application")


def pinned(tmp):
    coverage = json.loads((LANE / "coverage.json").read_text())
    check(coverage["runtime_snapshot"] == SNAPSHOT, "wrong snapshot")
    for name, digest in coverage["runtime_sha256"].items():
        check(hashlib.sha256((ROOT / "runtime" / name).read_bytes()).hexdigest() == digest,
              "pinned runtime changed")
    start = perf_counter_ns()
    modules = prove(tmp)
    print("Lean modules", modules, "including typed block and stream proofs, plus runtime emitter, ms",
          (perf_counter_ns() - start) // 1000000)
    elf, size, reserved = image(tmp)
    trace = boot(elf)
    check(trace == boot(elf), "pinned replay unstable")
    match = re.fullmatch(
        rf"Sloprove OS / RV64\nimage={size} reserved={reserved}\n"
        r"base=(\d+) hot=(\d+) rollback=(\d+) fixed=(\d+)\n"
        r"jobs=2 commits=32 checksum=4320 hot_switches=2 vetoes=1 invalid=refused\nPASS\n", trace)
    check(match and 0 < int(match[2]) < int(match[1]), "pinned replay failed")
    print(trace, end="")


def observe(tmp):
    trial = Trial("profile", TRAIN)
    elf, size, reserved = image(tmp, trial)
    report = boot(elf, trial)
    check(boot(elf, trial) == report, "profile unstable")
    cost, *visits = map(int, report.split())
    check(cost > 0 and visits == [sum(i < len(xs) for xs in TRAIN) for i in range(8)],
          "profile mismatch")
    print("profile visits", visits, "instructions", cost, "image", size, "reserved", reserved)
    return synthesize(visits), cost


def validate(report, trial):
    mode, slots, rows, runs = trial.mode, trial.slots(), trial.rows, trial.runs
    fault = 0 if trial.inject else 2
    lines = report.splitlines()
    check(len(lines) == len(rows), "wrong number of guest rows")
    totals = []
    for line, xs in zip(lines, rows):
        commits, disabled, *trace = map(int, line.split())
        check((commits, disabled, len(trace)) == (runs, int(runs > fault), 4*runs),
              "commit or rollback error")
        expected = sum(x < 7 for x in xs)
        for k in range(runs):
            cost, used, total, retries = trace[4*k:4*k+4]
            check(cost > 0 and total == (k+1)*expected and retries == int(k >= fault),
                  "incorrect result or retry")
            mask = 0
            if trial.audit:
                if mode == "compact" or (mode == "hot" and k in (1, 2)):
                    mask = (1 << len(xs)) - 1
                elif mode == "periodic" and k != 3:
                    mask = sum(slots[i % len(slots)] << i for i in range(len(xs)))
                elif mode == "memo" and k <= fault:
                    mask = hit_masks(xs)[int(k > 0)]
            check(used == mask, "dispatch order or post-fault fallback mismatch")
            totals.append(cost)
    return tuple(totals)


def recovery(tmp):
    # Retain one verified image while attempting invalid changes. The
    # altered file is a separate copy and must never reach the emulator.
    prior = Trial("periodic", (SAMPLE,), envelope([1, 0]), runs=1, audit=True)
    artifact, _, _ = image(tmp, prior)
    before = boot(artifact, prior)
    validate(before, prior)
    changed = tmp / "changed.elf"
    altered = bytearray(artifact.path.read_bytes())
    # Change just the signed immediate in the linked compact block, so
    # the ELF would still load and equality at six would silently change.
    needle = BLOCKS[1] + bytes.fromhex("67800000")
    check(altered.count(needle) == 1, "expected one compact predicate")
    altered[altered.index(needle) + 2] ^= 0x10
    changed.write_bytes(altered)
    invalid = [
        (replace(artifact, path=changed), prior),
        (artifact, replace(prior, policy=2)), (artifact, replace(prior, live=True)),
        (artifact, replace(prior, fuel=1)), (artifact, replace(prior, plan=BAD)),
        (artifact, replace(prior, plan=envelope([0, 1]))),
        (artifact, replace(prior, rows=((7, 7, 7, 7),))),
        (artifact, replace(prior, source="1:i64:bool:x<8")),
        (artifact, replace(prior, inject=True)),
    ]
    for candidate, trial in invalid:
        try:
            verify(candidate, trial)
        except ValueError:
            continue
        raise RuntimeError("stale or unbound update accepted")
    try:
        replay_model(tmp, replace(prior, source="1:i64:bool:x<8"))
    except ValueError as err:
        check(str(err) == "Lean refused typed predicate", "wrong refusal")
    else:
        raise RuntimeError("well-typed wrong intent accepted")
    check(boot(artifact, prior) == before, "refusal changed prior output")
    print("bound", SOURCE, "compact/reference elf sha256", artifact.sha256,
          "binding", artifact.binding, "refused", len(invalid), "changes and typed eight")
    fault = replace(prior, inject=True)
    failed, _, _ = image(tmp, fault)
    recovered = boot(failed, fault)
    validate(recovered, fault)
    check(recovered.split()[4] == before.split()[4] == "2", "recovery changed count")
    print("private fault, retries 1 commits 1 count 2, prior output preserved")


def memo_events(probe):
    # Independent literal trace for REPEATED. Commit fields are index,
    # total, retries, disabled, valid and attempted-hit mask.
    prefix = [(3, 1, 4, 0, 0, 1, 42), (3, 2, 8, 0, 0, 1, 43)]
    if probe == "clean":
        return prefix + [(3, 3, 12, 0, 0, 1, 43), (3, 4, 16, 0, 0, 1, 42),
                         (4, 4, 16, 0, 0, 1)]
    failed = probe == "compound"
    prefix.extend([
        (6, 2, 1, 6, 1, 0),  # retained valid key 6, bit flipped from 1 to 0
        (7, 2, 0, 1, 0, 0),  # rejected item zero, attempted hit, entry cleared
        (2, 2, 6, 4, 5 if failed else 4),  # full original-pair retry
    ])
    if failed:
        return prefix + [(5, 2, 8, 1, 1, 0)]
    return prefix + [(3, 3, 12, 1, 1, 0, 1), (3, 4, 16, 1, 1, 0, 0),
                     (4, 4, 16, 1, 1, 0)]


def periodic_events(trial):
    slots = trial.slots()
    mask = sum(slots[i % len(slots)] << i for i in range(len(SAMPLE)))
    # Commit records carry publications, sum, retries, disabled and mask.
    # Private records carry the prior publication index, completed item
    # count, candidate mask (first pass only) and both sides of the flip.
    expected = [(3, 1, 2, 0, 0, mask), (3, 2, 4, 0, 0, mask)]
    failed = trial.probe == "compound"
    fault = int(trial.probe != "clean")
    if fault:
        expected.extend([(1, 2, 4, mask, 2, 3), (2, 2, 4, 2, 3 if failed else 2)])
    if failed:
        expected.append((5, 2, 4, 1, 1))
    else:
        expected.extend([(3, 3, 6, fault, fault, mask),
                         (3, 4, 8, fault, fault, 0 if fault else mask),
                         (4, 4, 8, fault, fault)])
    return expected


def probe_boot(artifact, trial):
    # Only this diagnostic expects a failing virt test exit. A generic
    # failure, a missing event or an extra commit must still fail smoke.
    try:
        report = boot(artifact, trial)
        status = 0
    except subprocess.CalledProcessError as err:
        if trial.probe != "compound" or err.returncode != 1:
            raise
        report, status = err.output, err.returncode
    expected = memo_events(trial.probe) if trial.mode == "memo" else periodic_events(trial)
    check(status == int(trial.probe == "compound") and
          report == "".join(" ".join(map(str, row)) + "\n" for row in expected),
          f"unexpected {trial.probe} recovery trace or exit")
    return report


def compound_recovery(tmp, clean):
    start = perf_counter_ns()
    label = "memo" if clean.mode == "memo" else "generated"
    prior, _, _ = image(tmp, clean)
    prior = replace(prior, path=prior.path.rename(tmp / "clean.elf"))
    before = probe_boot(prior, clean)
    for probe, other in (("single", "compound"), ("compound", "single")):
        trial = replace(clean, probe=probe)
        artifact, size, reserved = image(tmp, trial)
        try:
            verify(artifact, replace(trial, probe=other))
        except ValueError:
            pass
        else:
            raise RuntimeError("fault setting not bound")
        report = probe_boot(artifact, trial)
        check(probe_boot(artifact, trial) == report, "recovery replay unstable")
        events = [tuple(map(int, line.split())) for line in report.splitlines()]
        changes = [(r[-2], r[-1]) for r in events if r[0] in (1, 2, 6) and r[-2] != r[-1]]
        tag, commits, total, retries, disabled = events[-1][:5]
        print(label, probe, "batch 3 injections", len(changes), changes, "retries", retries,
              "commits", commits, "count", total, "disabled", disabled, "refused", tag == 5,
              "image", size, "reserved", reserved, "binding", artifact.binding)
    check(probe_boot(prior, clean) == before, "faults changed clean replay")
    print(label, "clean replay unchanged, recovery controls ms",
          (perf_counter_ns() - start) // 1000000)


@dataclass(frozen=True)
class Measurement:
    # Every individual phase on every held-out row is a separate objective.
    guest: tuple
    host_ns: tuple


def dominates(trial, base):
    return (len(trial.guest) == len(base.guest)
            and all(a <= b for a, b in zip(trial.guest, base.guest))
            and any(a < b for a, b in zip(trial.guest, base.guest))
            and max(trial.host_ns) < min(base.host_ns))


def measure(tmp, label, mode, plan=b"", setup_ns=0, train_cost=0, source=SOURCE, rows=HELD_OUT):
    elapsed = []
    measures = []
    trial = Trial(mode, rows, plan, source)
    for _ in range(2):
        start = perf_counter_ns()
        elf, size, reserved = image(tmp, trial)
        phases = validate(boot(elf, trial), trial)
        elapsed.append(setup_ns + perf_counter_ns() - start)
        measures.append((size, reserved, sum(phases) + train_cost, *phases))
    # Independent trace build. Never include per-item tracing in timed code.
    audit = replace(trial, audit=True)
    audit_elf, _, _ = image(tmp, audit)
    validate(boot(audit_elf, audit), audit)
    print(label, "image reserved total", *measures[0][:3], "cold/warm/fault/post",
          [phases[i:i+4] for i in range(0, len(phases), 4)],
          "host ms", [t // 1000000 for t in elapsed])
    if plan or mode == "memo":
        print(label, "timed binding", elf.binding, "audit binding", audit_elf.binding)
    if measures[0] != measures[1]:
        print(label, "unstable measurements, no promotion")
        return None
    return Measurement(measures[0], tuple(elapsed))


def reuse_comparison(tmp, plan, setup_ns, cost):
    # Keep the original selection workload and v1 policy frozen. Memo is
    # an internal experiment only, with the same componentwise test.
    compound_recovery(tmp, Trial("memo", (REPEATED,), audit=True, probe="clean"))
    bases = [measure(tmp, "reuse " + m, m, rows=REUSE_ROWS) for m in BASES]
    bases.append(measure(tmp, "reuse generated", "periodic", plan, setup_ns, cost,
                         rows=REUSE_ROWS))
    result = measure(tmp, "reuse memo", "memo", rows=REUSE_ROWS)
    won = bool(result and all(b and dominates(result, b) for b in bases))
    print("memo counts/cold hits/warm hits", [
        (sum(x < 7 for x in row), *(mask.bit_count() for mask in hit_masks(row)))
        for row in REUSE_ROWS], "diagnostic Pareto gain", won)


def window_comparison(tmp):
    # Apply the unchanged all-objectives rule to the separate workload.
    # A diagnostic win alone cannot change the pinned guest or v1 plan.
    samples = rolling.benchmark(tmp)
    candidate = samples.pop("synth")
    won = bool(candidate and all(base and dominates(Measurement(*candidate), Measurement(*base))
                                 for base in samples.values()))
    print("window diagnostic Pareto gain", won, "baseline retained" if not won else "review only")


def run(tmp, xs, proposal, source):
    overall = perf_counter_ns()
    wasm_checks.smoke()
    max8_checks.smoke()
    controls()
    pinned(tmp)
    recovery(tmp)
    window_comparison(tmp)
    try:
        replay_model(tmp, Trial("compact", (xs,), source=source, runs=1))
    except ValueError as err:
        print("application rejected,", err, "retaining fixed compact")
        source, proposal, refused = SOURCE, None, True
    else:
        refused = False
    start = perf_counter_ns()
    raw, cost = observe(tmp)
    admit_plan(raw)
    setup_ns = perf_counter_ns() - start
    print("generated", raw.decode())
    candidates = {"generated": (raw, setup_ns, cost)}
    requested = "generated"
    if proposal is not None:
        requested = "offered"
        start = perf_counter_ns()
        try:
            offered = proposal.encode("utf-8")
            admit_plan(offered)
        except ValueError:
            print("offered rejected, retaining compact")
        else:
            candidates[requested] = (offered, perf_counter_ns() - start, 0)

    # Freeze candidates before looking at any held-out results.
    compound_recovery(tmp, Trial("periodic", (SAMPLE,), raw, audit=True, probe="clean"))
    reuse_comparison(tmp, raw, setup_ns, cost)
    baselines = [measure(tmp, mode, mode) for mode in BASES]
    selected = b""
    zero_model = None
    for label, (plan, setup, training) in candidates.items():
        result = measure(tmp, label, "periodic", plan, setup, training, source)
        comparisons = baselines if label == "generated" else [*baselines, zero_model]
        won = bool(result and all(b and dominates(result, b) for b in comparisons))
        if label == "generated":
            zero_model = result
        print(label, "eligible" if won else "no Pareto gain")
        if won and label == requested and not refused:
            selected = plan
    print("benchmark rows each had one retry, four commits and unchanged counts")

    # A fresh boot runs the user's requirement once with the retained choice.
    mode = "periodic" if selected else "compact"
    trial = Trial(mode, (xs,), selected, source, runs=1)
    elf, size, reserved = image(tmp, trial)
    report = boot(elf, trial)
    cost, = validate(report, trial)
    print("selected", requested if selected else "compact", "items", len(xs),
          "count", int(report.split()[4]), "commits 1 instructions", cost,
          "image", size, "reserved", reserved)
    print("selection binding", elf.binding, "elapsed ms", (perf_counter_ns()-overall)//1000000)


class Once(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest) is not None:
            parser.error(f"duplicate {option_string}")
        setattr(namespace, self.dest, values)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--app", action=Once, help="typed predicate, exactly 1:i64:bool:x<7")
    parser.add_argument("--proposal", action=Once, help="optional compact v1 JSON, at most 512 bytes")
    parser.add_argument("--threshold", action=Once, help="only 7 is supported")
    parser.add_argument("values", nargs="*", help="1 to 64 signed RV64 decimal integers")
    args = parser.parse_args()
    try:
        xs = SAMPLE if args.threshold is None and not args.values else stream(args.threshold, args.values)
    except ValueError as err:
        parser.error(str(err))
    try:
        with tempfile.TemporaryDirectory(dir=LANE) as tmp:
            run(Path(tmp), xs, args.proposal, SOURCE if args.app is None else args.app)
    except subprocess.CalledProcessError as err:
        print(err.output, file=sys.stderr)
        raise SystemExit("tool failed, no selection") from err
    except subprocess.TimeoutExpired as err:
        raise SystemExit("tool timed out, no selection") from err


if __name__ == "__main__":
    main()
