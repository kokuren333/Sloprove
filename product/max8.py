"""Compile and replay the public max8-v1 fixture or one bounded JSON request."""

import argparse
import json
import subprocess
import sys
from pathlib import Path
from time import perf_counter_ns

import max8_bench
from max8_native import native
from optimize import COMMON, LEAN, imports


CONTRACT = json.loads(Path("product/max8.json").read_text(encoding="utf-8"))
LIMITS = CONTRACT["limits"]
VM_MODULES = COMMON[:COMMON.index("AxiomVM/Encoding") + 1]
TREES = {
    "reference": [[[[[[[0, 1], 2], 3], 4], 5], 6], 7],
    "balanced": [[[0, 1], [2, 3]], [[4, 5], [6, 7]]],
}


def unique(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate key")
    return dict(pairs)


def request(data):
    if len(data) > LIMITS["input_bytes"]:
        raise ValueError("input too large")
    obj = json.loads(data.decode("utf-8"), object_pairs_hook=unique)
    if type(obj) is not dict or obj.keys() != {"stream", "starts"}:
        raise ValueError("expected stream and starts")
    xs, starts = obj["stream"], obj["starts"]
    if (type(xs) is not list or not 8 <= len(xs) <= LIMITS["stream_length"]
            or any(type(x) is not int or not -(2**31) <= x < 2**31 for x in xs)):
        raise ValueError("invalid i32 stream")
    if (type(starts) is not list or not 1 <= len(starts) <= LIMITS["starts_length"]
            or any(type(i) is not int or not 0 <= i <= len(xs) - 8 for i in starts)):
        raise ValueError("invalid starts")
    return obj


def check_replay(report, expected, sse2=False):
    trees = dict(TREES, sse2=CONTRACT["sse2"]["tree"]) if sse2 else TREES
    pinned = dict(trees, vm_bits=LIMITS["vm_bits_per_node"],
                  results=[[x] * len(trees) for x in expected])
    # Keep JSON numbers distinct from Booleans and integral floats.
    if json.dumps(report, sort_keys=True) != json.dumps(pinned, sort_keys=True):
        raise ValueError("unexpected VM replay")


def replay(windows, expected, sse2=False):
    with imports(VM_MODULES) as env:
        for name in ("Max8Spec", "Max8VM", "Max8Proof"):
            target = Path(env["LEAN_PATH"], name + ".olean")
            subprocess.run([*LEAN, "-R", "product", "-o", target, f"product/{name}.lean"],
                           capture_output=True, check=True, env=env, timeout=30)
        data = "".join(" ".join(map(str, xs)) + "\n" for xs in windows)
        flags = ["--sse2"] if sse2 else []
        proc = subprocess.run([*LEAN, "--run", "product/Max8Run.lean", str(len(windows)), *flags],
                              capture_output=True, check=True, env=env, timeout=30,
                              input=data, text=True)
        report = json.loads(proc.stdout, object_pairs_hook=unique)
        check_replay(report, expected, sse2)
        return report


def compile_request(obj, compare, trace=False, bench=False, sse2=False):
    experiment_start = perf_counter_ns()
    xs, starts = obj["stream"], obj["starts"]
    windows = [xs[i:i + 8] for i in starts]
    expected = [max(w) for w in windows]
    if obj == CONTRACT["fixture"] and expected != CONTRACT["expected"]:
        raise ValueError("fixture mismatch")
    start = perf_counter_ns()
    report = replay(windows, expected, sse2)
    shared = perf_counter_ns() - start
    common = dict(schema=CONTRACT["schema"], workload=CONTRACT["workload"], input=obj,
                  target=CONTRACT["target"], verification=CONTRACT["proof"],
                  python=sys.version.split()[0], lean=Path("lean-toolchain").read_text().strip())
    if compare:
        common["shared_lean_build_replay_wall_ns"] = shared
    rows = []
    kernels = {} if bench else None
    variants = list(TREES) + (["gcc", "clang"] if compare else [])
    if sse2:
        variants.append("sse2")
    for variant in variants:
        tree = report.get(variant)
        start = perf_counter_ns()
        row = native(variant, tree, windows, expected, compare,
                     CONTRACT["trace"] if trace else None, kernels)
        if bench and variant in kernels:
            row["metrics"]["native_setup_wall_ns"] = perf_counter_ns() - start
        if tree is not None:
            row.update(tree=tree, vm_bits_per_node=report["vm_bits"])
        if variant == "sse2":
            row["verification"] = CONTRACT["sse2"]["proof"]
        rows.append(dict(common, variant=variant, **row))
    if bench:
        max8_bench.measure(rows, kernels, CONTRACT["bench"], request, experiment_start)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--stdin", action="store_true", help="read a stream and starts object to EOF")
    parser.add_argument("--compare", action="store_true", help="include GCC and Clang and wall times")
    parser.add_argument("--sse2", action="store_true", help="append the experimental SSE2 reduction")
    parser.add_argument("--trace", action="store_true", help="replay instrumented copies with --compare")
    parser.add_argument("--bench", action="store_true", help="time the fixed native panel with --compare")
    args = parser.parse_args()
    if args.trace and not args.compare:
        parser.error("--trace requires --compare")
    if args.bench and (not args.compare or args.stdin or args.trace):
        parser.error("--bench requires --compare and excludes --stdin and --trace")
    try:
        data = (sys.stdin.buffer.read(LIMITS["input_bytes"] + 1) if args.stdin
                else json.dumps(CONTRACT["fixture"]).encode())
        obj = request(data)
    except (ValueError, RecursionError):
        sys.exit("invalid max8 request")
    try:
        rows = compile_request(obj, args.compare, args.trace, args.bench, args.sse2)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"max8 build or replay failed ({type(error).__name__})")
    # Publish only after every requested replay has passed.
    print("\n".join(json.dumps(row, sort_keys=True, separators=(",", ":")) for row in rows))


if __name__ == "__main__":
    main()
