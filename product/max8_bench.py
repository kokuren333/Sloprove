"""Bounded public Max8 panel. Time the checked mappings with one native caller."""

import ctypes
import json
import tempfile
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from max8_native import FLAGS, tool


CALLER = """void batch(int (*kernel)(const int *), const int *stream,
           const int *starts, unsigned count, unsigned passes, int *out) {
    for (unsigned p = 0; p < passes; ++p)
        for (unsigned i = 0; i < count; ++i)
            *out++ = kernel(stream + starts[i]);
}
"""
I32 = ctypes.c_int32
PTR = ctypes.POINTER(I32)


def build_caller(compiler):
    with tempfile.TemporaryDirectory(dir="product", prefix="max8-") as tmp:
        path = Path(tmp, "batch.so")
        tool([compiler, *FLAGS, "-x", "c", "-", "-o", str(path)], tmp, CALLER)
        batch = ctypes.CDLL(str(path.resolve())).batch
        batch.argtypes = [ctypes.c_void_p, PTR, PTR, ctypes.c_uint, ctypes.c_uint, PTR]
        batch.restype = None
        return batch


def panel(config, request):
    lo, hi = -(2**31), 2**31 - 1
    stream = [(37 * i % 257) - 128 for i in range(config["stream_length"])]
    stream[:24] = [lo] * 8 + [-7, -6, -5, -4, -3, -2, -1, -1] + [hi, lo] * 4
    count = config["windows_per_profile"]
    strides = config["strides"]
    profiles = {f"stride{s}": [s * i for i in range(count)] for s in strides}
    for block in config["alternating_blocks"]:
        starts = [0]
        for step in range(count - 1):
            starts.append(starts[-1] + strides[(step // block) % 2])
        profiles[f"block{block}"] = starts
    records = {}
    for name, starts in profiles.items():
        # Use the launcher's full range checks before passing any pointer to C.
        request(json.dumps(dict(stream=stream, starts=starts)).encode())
        results = [sorted(stream[i:i+8])[-1] for i in starts]
        records[name] = dict(starts=starts, results=results)
    return stream, records


def sample(batch, kernel, stream, starts, expected, output, passes):
    count = len(starts)
    size = count * passes * ctypes.sizeof(I32)
    if (passes < 1 or count < 1 or len(expected) != count * ctypes.sizeof(I32)
            or size > len(output)):
        raise ValueError("invalid native batch size")
    # Poison every slot, including repeated passes. A missed store must fail
    # even if the previous variant returned exactly the same sequence.
    view = memoryview(output)[:size]
    view[:] = bytes(b ^ 255 for b in expected) * passes
    dest = (I32 * (count * passes)).from_buffer(view)
    start = perf_counter_ns()
    batch(kernel, stream, starts, count, passes, dest)
    elapsed = perf_counter_ns() - start
    actual = output if size == len(output) else output[:size]
    if actual != expected * passes:
        raise ValueError("native batch mismatch")
    return elapsed


def rotate(names, offset):
    k = offset % len(names)
    return names[k:] + names[:k]


def crossover(extra_ns, saving_ns, passes):
    """Whole six-profile panels to recover setup at the observed batch rate."""
    if saving_ns <= 0:
        return None
    return (max(0, extra_ns) * passes + saving_ns - 1) // saving_ns


def compare(costs, passes, experiment_ns):
    # Pick once over the whole mix. Never switch compilers between profiles.
    compilers = [v for v in ("gcc", "clang") if v in costs]
    fixed = ["reference", *compilers]
    for cost in costs.values():
        cost["total_wall_ns"] = cost["setup_wall_ns"] + cost["median_execution_wall_ns"]
        cost["comparisons"] = {}
    pools = [("compiler", compilers), ("fixed", fixed)]
    if "sse2" in costs:
        pools.append(("existing", ["reference", "balanced", *compilers]))
    for pool, choices in pools:
        fastest = min(choices, key=lambda v: costs[v]["median_execution_wall_ns"])
        cheapest = min(choices, key=lambda v: costs[v]["total_wall_ns"])
        base = costs[fastest]
        for cost in costs.values():
            saving = base["median_execution_wall_ns"] - cost["median_execution_wall_ns"]
            extra = cost["setup_wall_ns"] - base["setup_wall_ns"]
            cost["comparisons"][pool] = dict(
                fastest=fastest, cheapest_total=cheapest,
                extra_setup_wall_ns=extra, execution_saving_wall_ns=saving,
                total_delta_wall_ns=cost["total_wall_ns"] - costs[cheapest]["total_wall_ns"],
                break_even_panels=crossover(extra, saving, passes),
                experiment_break_even_panels=crossover(
                    experiment_ns - base["setup_wall_ns"], saving, passes))


def measure(rows, kernels, config, request, experiment_start):
    start = perf_counter_ns()
    compiler = rows[0]["compiler"]
    batch = build_caller(compiler)
    caller_ns = perf_counter_ns() - start
    stream, profiles = panel(config, request)
    xs = (I32 * len(stream))(*stream)
    count = config["windows_per_profile"]
    passes = config["passes_per_sample"]
    inputs = {name: ((I32 * count)(*p["starts"]), bytes((I32 * count)(*p["results"])))
              for name, p in profiles.items()}
    output = bytearray(config["max_output_bytes"])
    common_ns = perf_counter_ns() - start

    names = list(kernels)
    checks = {}
    samples = {v: {p: [] for p in profiles} for v in names}
    for v in names:
        start = perf_counter_ns()
        for starts, expected in inputs.values():
            sample(batch, kernels[v], xs, starts, expected, output, 1)
        checks[v] = perf_counter_ns() - start

    # Rotate both the starting profile and the first variant deterministically.
    order = list(profiles)
    for r in range(-config["warmup_rounds"], config["sample_rounds"]):
        for p in rotate(order, r):
            for v in rotate(names, r + order.index(p)):
                elapsed = sample(batch, kernels[v], xs, *inputs[p], output, passes)
                if r >= 0:
                    samples[v][p].append(elapsed)
    experiment_ns = perf_counter_ns() - experiment_start

    costs = {}
    for row in rows:
        v = row["variant"]
        if v not in kernels:
            row["bench"] = dict(method=config["method"], status="skipped", correct=None,
                                metrics={}, reason=row["reason"])
            continue
        lean_ns = row["shared_lean_build_replay_wall_ns"] if "tree" in row else 0
        setup = common_ns + checks[v] + lean_ns + row["metrics"]["native_setup_wall_ns"]
        rounds = [sum(times) for times in zip(*samples[v].values())]
        costs[v] = dict(shared_caller_build_load_wall_ns=caller_ns, shared_setup_wall_ns=common_ns,
                        preflight_wall_ns=checks[v], setup_wall_ns=setup,
                        samples_wall_ns=samples[v], round_wall_ns=rounds,
                        median_execution_wall_ns=median(rounds), experiment_wall_ns=experiment_ns)
        row["bench"] = dict(method=config["method"], status="measured", correct=True,
                            parameters=config, stream=stream, profiles=profiles, variants=names,
                            profile_order=order, caller_compiler=compiler,
                            caller_version=rows[0]["version"], caller_flags=FLAGS,
                            clock="perf_counter_ns", calls_per_sample=count * passes,
                            calls_per_round=count * passes * len(profiles), metrics=costs[v])
    compare(costs, passes, experiment_ns)
