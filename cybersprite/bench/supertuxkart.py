"""Check synthetic SuperTuxKart 1.5 CPU frame diagnostics offline."""

import json
import re
import sys


MAX_BYTES = 1_048_576
MAX_ROWS = 59_999  # Stay below the profiler's 60,000-slot ring.
MAX_US = 2**31 - 1
ENGINE = "SuperTuxKart 1.5"
REPLAY = "benchmark_black_forest.replay"
CPU_HEADER = '#  "Main loop(1)",   "Update race(2)",'
TOTAL_HEADER = "Total frame count, Total profiling time (ms),"
NUMBER = r"(0|[1-9][0-9]{0,9})"
ROW = re.compile(rf"{NUMBER}, {NUMBER},")


def unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def report(status, **details):
    return dict(schema="sloprove-bench-v1", workload="supertuxkart-frames-v1",
                variant="reference", status=status, correct=None, metrics={},
                comparable=False, boundary="offline CPU frame diagnostics", **details)


def check(raw):
    if len(raw) > MAX_BYTES:
        return report("failed", reason="oversized record")
    try:
        doc = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    except (ValueError, RecursionError):
        return report("failed", reason="invalid JSON or duplicate key")
    if doc == {"source": "unavailable"}:
        return report("skipped", reason="no engine run")
    fields = {"source", "engine", "replay", "exit_code", "cpu_0", "perf_totals", "perf_slow"}
    if (not isinstance(doc, dict) or doc.keys() != fields
            or doc["source"] != "synthetic" or doc["engine"] != ENGINE
            or doc["replay"] != REPLAY or type(doc["exit_code"]) is not int
            or doc["exit_code"] != 0):
        return report("failed", reason="invalid record or configuration")

    lines = doc["cpu_0"]
    if (not isinstance(lines, list) or not 2 <= len(lines) - 1 <= MAX_ROWS
            or lines[0] != CPU_HEADER):
        return report("failed", reason="invalid CPU profile")
    frames = []
    for index, line in enumerate(lines[1:]):
        match = ROW.fullmatch(line) if isinstance(line, str) else None
        if not match:
            return report("failed", reason="invalid CPU row", index=index)
        elapsed, update = map(int, match.groups())
        # Require the synthetic leading zero. Later zeros could hide missing data.
        if (elapsed == 0) != (index == 0) or not update <= elapsed <= MAX_US:
            return report("failed", reason="invalid marker duration", index=index)
        if index:
            frames.append(elapsed)

    total = sum(frames)
    if total > MAX_US:
        return report("failed", reason="profiling time exceeds signed 32 bits")
    if doc["perf_totals"] != [TOTAL_HEADER, f"{len(frames)}, {total // 1000},"]:
        return report("failed", reason="invalid performance totals")
    # First two fields of the native slow-frame row at target FPS 60.
    slow = sum(us > 1_000_000 // 60 for us in frames)
    if doc["perf_slow"] != f"60, {slow},":
        return report("failed", reason="invalid slow frame count")

    frames.sort()
    rank = (99 * len(frames) + 99) // 100
    return report("fixture", source="synthetic", engine=ENGINE, replay=REPLAY,
                  diagnostics=dict(frames=len(frames), total_ms=total // 1000,
                                   slow_at_60_fps=slow, p99_us=frames[rank - 1],
                                   max_us=frames[-1]))


def main():
    if len(sys.argv) != 1:
        print("Expected one JSON record on stdin and no arguments", file=sys.stderr)
        return 2
    result = check(sys.stdin.buffer.read(MAX_BYTES + 1))
    print(json.dumps(result, separators=(",", ":")))
    return 2 if result["status"] == "failed" else 0


if __name__ == "__main__":
    sys.exit(main())
