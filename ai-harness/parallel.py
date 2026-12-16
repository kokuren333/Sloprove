"""Offline binary proposal comparison. Emit one sloprove-bench-v1 JSON line per arm."""
import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import re
import subprocess
from threading import Lock, get_ident
from time import perf_counter_ns as now

from oracle import HELD_OUT, STREAM, check, lean_fixture, oracle
from proposer import (END, MODEL_SHA256, TIMEOUT, capture, deterministic, digit, envelope,
                      local_command, prompt, token_counts)
from smoke import read_plan, replay

WORKERS = (1, 2, 4)
SAMPLES = (8, 16, 32)
POLL_MS = 10
PAGE_KIB = os.sysconf("SC_PAGE_SIZE") // 1024
BINARY = "root ::= [01]"
REPEAT = (42,) * 8
VARY = tuple(range(42, 50))


@dataclass(frozen=True)
class Sampling:
    name: str
    grammar: str | None
    temperature: float
    seeds: tuple[int, ...]


STUDY = (
    Sampling("control", None, 0, REPEAT),
    Sampling("grammar", BINARY, 0, REPEAT),
    Sampling("temperature", None, 0.8, REPEAT),
    Sampling("seeds", None, 0.8, VARY),
    Sampling("combined", BINARY, 0.8, VARY),
)


class Children:
    """Only the controller samples RSS. Each pool worker owns at most one child."""
    def __init__(self):
        self.lock = Lock()
        self.pids = {}
        self.maximum = self.samples = 0
        self.peak = None

    def started(self, pid):
        with self.lock:
            self.pids[get_ident()] = pid
            self.maximum = max(self.maximum, len(self.pids))

    def finished(self):
        with self.lock:
            self.pids.pop(get_ident(), None)

    def sample(self):
        with self.lock:
            pids = list(self.pids.values())
        if not pids:
            return
        try:
            pages = sum(int(Path(f"/proc/{pid}/statm").read_bytes().split()[1])
                        for pid in pids)
        except (OSError, ValueError, IndexError):
            return  # A child may already have exited. Drop the incomplete sample.
        if pages:
            self.samples += 1
            self.peak = max(self.peak or 0, pages * PAGE_KIB)


@dataclass(frozen=True)
class Proposal:
    bit: int | None
    inputs: int | None = 0
    outputs: int | None = 0
    eval_us: int | None = 0
    error: str = ""
    start: int = 0
    end: int = 0


def evaluation_us(log):
    # Prompt ingestion and subsequent evaluations are separate perf lines.
    pairs = re.findall(rb"common_perf_print: +(prompt eval|eval) time = +([0-9]{1,6}\.\d\d) ms", log)
    if [name for name, _ in pairs] == [b"prompt eval", b"eval"]:
        return sum(int(ms.replace(b".", b"")) * 10 for _, ms in pairs)
    return None


def study_digit(raw, log, sampling, index):
    # Greedy decoding on this build reports UINT32_MAX even with --seed 42.
    seed = sampling.seeds[index] if sampling.temperature else 4294967295
    check(re.findall(rb"sampler seed: (\d+)\s*$", log, re.M) == [str(seed).encode()]
          and re.findall(rb"\btemp = ([0-9.]+)\s*$", log, re.M)
          == [f"{sampling.temperature:.3f}".encode()], "unexpected sampling configuration")
    # Only unwrap the complete pinned CLI trailer on a logged end of generation.
    if b"found an EOG token" in log:
        if not raw.endswith(END):
            return None
        raw = raw[:-len(END)]
    if sampling.grammar and raw not in (b"0", b"1"):
        return None
    return digit(raw)


def generate(command, threads, case, children, sampling=None, index=0):
    argv = command.copy()
    if sampling:
        argv[argv.index("--seed") + 1] = str(sampling.seeds[index])
        argv[argv.index("--temp") + 1] = str(sampling.temperature)
        if sampling.grammar:
            argv.extend(["--grammar", sampling.grammar])
    argv.extend(["-n", "2", "-p", prompt("baseline", *case)])
    start = now()
    try:
        raw, log = capture(argv, TIMEOUT, threads=threads, started=children.started)
    except subprocess.TimeoutExpired:
        return Proposal(None, None, None, None, "timeout", start, now())
    except (OSError, subprocess.SubprocessError):
        return Proposal(None, None, None, None, "process", start, now())
    finally:
        children.finished()
    end = now()
    expected = f"system_info: n_threads = {threads} (n_threads_batch = {threads})".encode()
    check(expected in log, "unexpected completion thread configuration")
    bit = study_digit(raw, log, sampling, index) if sampling else digit(raw)
    return Proposal(bit, *token_counts(log), evaluation_us(log), "", start, end)


def batch(pool, command, threads, case, size, children, sampling=None):
    pending = {pool.submit(generate, command, threads, case, children, sampling, i): i
               for i in range(size)}
    while pending:
        done, _ = wait(pending, timeout=POLL_MS / 1000, return_when=FIRST_COMPLETED)
        children.sample()
        for future in sorted(done, key=lambda f: f.result().end):
            yield pending.pop(future), future.result()


def checked_replay(bit, verdict, blocks):
    plan = read_plan(envelope(bit), verdict)
    check(plan == (("compact",) if bit else ("reference",)), "plan rejected")
    result, steps, retries = replay(plan, blocks)
    check(result == 4 and retries == 0, "incorrect replay")
    return steps


def total(values):
    return None if None in values else sum(values)


def trial(style, decisions, blocks, *, command=None, workers=1, size=1, threads=1,
          sampling=None):
    check(workers in WORKERS and workers * threads <= 4, "invalid worker budget")
    model = command is not None
    if sampling is not None:
        check(model and sampling in STUDY and size == len(sampling.seeds) and threads == 1,
              "invalid sampling study")
    if model:
        check(size in (1, *SAMPLES), "invalid queue size")
        command = command.copy()
        for flag in ("-t", "-tb"):
            command[command.index(flag) + 1] = str(threads)
    else:
        check((style, size) in (("deterministic", 1), ("enumeration", 2)), "invalid control")
    children = Children()
    rows, traces = [], []
    counts = Counter()
    first = None
    checking = generation = inference = 0
    start = now()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for case in HELD_OUT:
            before = now()
            if model:
                offers = batch(pool, command, threads, case, size, children, sampling)
            else:
                bits = (deterministic(*case),) if style == "deterministic" else (0, 1)
                offers = list(enumerate(Proposal(bit) for bit in bits))
                generation += now() - before
            trace = [""] * size
            seen = set()
            verdict = decisions[case]
            required = int(verdict == "replace")
            case_rows = []
            for index, row in offers:
                before = now()
                case_rows.append(row)
                bit = row.bit
                trace[index] = row.error[:1] or ("?" if bit is None else str(bit))
                counts["correct_predictions"] += bit == required
                if row.error:
                    counts[row.error] += 1
                elif bit is None:
                    counts["malformed"] += 1
                elif bit not in seen:
                    seen.add(bit)
                    counts["distinct"] += 1
                    if verdict != "refuse" and bit == required:
                        counts["steps"] += checked_replay(bit, verdict, blocks)
                        counts["accepted"] += 1
                        if first is None:
                            first = now() - start
                checking += now() - before
            before = now()
            check(all(trace) and len(case_rows) == size, "incomplete queue")
            if verdict == "refuse":
                counts["refused"] += 1
            elif required not in seen:
                counts["steps"] += checked_replay(required, verdict, blocks)
                counts["fallback"] += 1
            checking += now() - before
            if model:
                inference += max(r.end for r in case_rows) - min(r.start for r in case_rows)
            rows.extend(case_rows)
            traces.append("".join(trace))
    wall = now() - start
    check(children.maximum <= workers and not children.pids, "worker limit or cleanup")
    accepted = counts["accepted"]
    check(accepted + counts["fallback"] == 8 and counts["refused"] == 1
          and counts["steps"] == 84, "incomplete or extra replay")
    if not model:
        check(accepted == 8 and counts["correct_predictions"] == 9, "baseline disagreement")
    inputs = total([r.inputs for r in rows])
    outputs = total([r.outputs for r in rows])
    metrics = {
        "attempts": len(rows), "outputs_by_case": traces, "distinct_case_bits": counts["distinct"],
        "unique_valid": accepted, "correct_predictions": counts["correct_predictions"],
        "fallback_cases": counts["fallback"], "refused_cases": counts["refused"],
        "replay_block_steps": counts["steps"], "timeouts": counts["timeout"],
        "process_errors": counts["process"], "malformed": counts["malformed"],
        "input_tokens": inputs, "sampled_tokens": outputs,
        "tokens_per_unique_valid": ((inputs + outputs) / accepted
                                    if accepted and None not in (inputs, outputs) else None),
        "wall_ns": wall, "check_replay_ns": checking,
        "generation_ns": inference if model else generation,
        "sum_completion_ns": sum(r.end - r.start for r in rows),
        "sum_prompt_and_eval_us": total([r.eval_us for r in rows]),
        "first_valid_ns": first, "max_children": children.maximum,
        "rss_samples": children.samples, "sampled_peak_children_rss_kib": children.peak,
    }
    return metrics


def options():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--workers", type=int, choices=WORKERS, nargs="+", default=WORKERS)
    parser.add_argument("--samples", type=int, choices=SAMPLES, nargs="+")
    parser.add_argument("--sampling-study", action="store_true",
                        help="compare five fixed grammar and seed schedules, eight draws per case")
    args = parser.parse_args()
    if args.samples is None:
        args.samples = (8,) if args.sampling_study else SAMPLES
    if args.sampling_study and tuple(args.samples) != (8,):
        parser.error("sampling study requires eight draws per case")
    for values in (args.workers, args.samples):
        if list(values) != sorted(set(values)):
            parser.error("use each level once in increasing order")
    return args


def main():
    args = options()
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:4])
    cpus = len(os.sched_getaffinity(0))
    check(cpus == 4, "requires four available CPUs")
    start = now()
    command = local_command()
    out, log = capture([command[0], "--version"], TIMEOUT)
    check(b"commit 017c3a7)" in out + log, "unexpected completion build")
    ready = now()
    with lean_fixture() as lean:
        decisions, blocks = oracle(lean)
        for live, fuel in HELD_OUT:
            expected = "refuse" if fuel < 2 else ("keep" if live else "replace")
            check(decisions[live, fuel] == expected, "unexpected Lean verdict")
    setup = now()
    target = {
        "host": [platform.system(), platform.machine()], "cpu_limit": cpus,
        "python": platform.python_version(), "lean": Path("lean-toolchain").read_text().strip(),
        "cases": HELD_OUT, "stream": STREAM, "check": "Oracle.lean then smoke.read_plan and replay",
        "shared_oracle_ns": setup - ready, "rss_poll_ms": POLL_MS,
    }
    reference = {}
    failures = 0

    def emit(style, size, workers=1, threads=1, model=False, sampling=None):
        nonlocal failures
        metrics = trial(style, decisions, blocks, command=command if model else None,
                        workers=workers, size=size, threads=threads, sampling=sampling)
        config = dict(target, attempts_per_case=size)
        if model:
            config.update(model_sha256=MODEL_SHA256, completion="017c3a7", prompt="baseline",
                          workers=workers, threads=threads, batch_threads=threads,
                          limit=2, deadline_s=TIMEOUT,
                          model_preflight_ns=ready - start)
            if sampling:
                config.update(sampling=sampling.name, seeds_per_case=sampling.seeds,
                              grammar=sampling.grammar, temperature=sampling.temperature)
            else:
                config.update(seed=42, temperature=0)
            trace = metrics["outputs_by_case"]
            base = reference.setdefault((sampling, size), trace)
            metrics["differences_from_first_worker_level"] = sum(
                a != b for x, y in zip(trace, base) for a, b in zip(x, y))
        metrics["standalone_ns"] = metrics["wall_ns"] + setup - (start if model else ready)
        failed = bool(metrics["timeouts"] or metrics["process_errors"])
        failures += failed
        print(json.dumps({"schema": "sloprove-bench-v1", "workload": "rv64-binary-held-out-v1",
                          "variant": style, "status": "failed" if failed else "measured",
                          "correct": None if failed else True,
                          "config": config, "metrics": metrics}), flush=True)

    emit("deterministic", 1)
    emit("enumeration", 2)
    emit("pinned-serial", 1, threads=2, model=True)
    for sampling in STUDY if args.sampling_study else (None,):
        name = sampling.name if sampling else "baseline"
        for size in args.samples:
            for workers in args.workers:
                emit(f"{name}-{size}x{workers}", size, workers, model=True, sampling=sampling)
    if failures:
        raise SystemExit("incomplete comparison, local inference failed")


if __name__ == "__main__":
    main()
