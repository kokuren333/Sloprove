"""Rank fixed Wasm plans on pinned fixtures. Emit JSON only."""
import argparse
from itertools import permutations
import json
import subprocess
from time import perf_counter_ns as now

from proposer import END, complete, local_command
from wasm_check import PASS, Refusal, check_plan, digest, inspect, require
from wasm_fixtures import preflight

CHOICES = {"K": None, "A": 0, "B": 1, "C": 2}
ORDERS = tuple("".join(p) for p in permutations(CHOICES))
GRAMMAR = "root ::= " + " | ".join(f'"{p}"' for p in ORDERS)
LIMIT = 8


def prompt(source, fresh_zero):
    segments = inspect(source).segments
    rows = ["K keep"]
    for label, index in list(CHOICES.items())[1:]:
        if index >= len(segments):
            rows.append(f"{label} absent")
        else:
            s = segments[index]
            rows.append(f"{label} offset={s.offset} bytes={len(s.payload)} "
                        f"zero={int(not any(s.payload))} last={int(index == len(segments)-1)}")
    return ("Rank Wasm plans by valid bytes saved. Remove only a last all-zero "
            "segment if fresh_zero=1. Otherwise keep. Rank absent entries last.\n"
            f"fresh_zero={int(fresh_zero)}\n" + "\n".join(rows) +
            "\nReply with K A B C once each, best first, no spaces.\nOrder:")


def parse_order(raw):
    if raw is None or not raw.endswith(END):
        return None
    order = raw[:-len(END)]
    return next((p for p in ORDERS if p.encode() == order), None)


def record(source, output, index, fresh_zero):
    checks = []
    segment = None
    if index is not None:
        segment = inspect(source).segments[index]
        checks += ["final_active_zero", "in_bounds", "no_prior_overlap", "no_data_count",
                   "exact_deletion"]
    return {
        "schema": "sloprove-wasm-v1", "pass": PASS if index is not None else "no-change",
        "segment_index": index, "assumptions": {"fresh_zero": fresh_zero},
        "offset": segment.offset if segment else None,
        "payload_bytes": len(segment.payload) if segment else None,
        "input_sha256": digest(source), "input_bytes": len(source),
        "output_sha256": digest(output), "output_bytes": len(output),
        "checks": checks,
        "proof_scope": "Empirical fixture checks only. No Lean theorem.",
    }


def trial(source, pilot, fresh_zero, arm, command=None):
    start = now()
    inputs = sampled = 0
    error = None
    if arm == "smol":
        raw, inputs, sampled, failed = complete(command, prompt(source, fresh_zero),
                                               LIMIT, GRAMMAR)
        order = parse_order(raw)
        if failed or order is None or inputs is None or sampled is None:
            error = "completion" if failed else "framing or accounting"
            order = ""
    elif arm == "enumerate":
        order = "".join(CHOICES)
    else:
        require(arm == "keep", "unknown arm")
        order = "K"
    proposed = now()
    attempts = []
    first = best = None
    valid = 0
    for label in order:
        index = CHOICES[label]
        before = now()
        try:
            output = check_plan(source, pilot, index, fresh_zero)
        except Refusal as exc:
            reason = str(exc)
        else:
            reason = None
            valid += 1
            if len(output) < len(source) and first is None:
                first = now() - start
            if best is None or len(output) < best["output_bytes"]:
                best = record(source, output, index, fresh_zero)
        attempts.append({"choice": label, "refusal": reason, "validation_ns": now() - before})
    return {
        "order": order, "error": error, "attempts": attempts, "valid": valid,
        "prompt_tokens": inputs, "sampled_tokens": sampled, "proposal_ns": proposed - start,
        "validation_ns": sum(row["validation_ns"] for row in attempts),
        "first_profitable_ns": first, "total_ns": now() - start, "selected": best,
    }


def compare(fresh_zero, model):
    start = now()
    modules, trace = preflight()
    ready = now()
    command = local_command() if model else None
    model_setup = now() - ready if model else 0
    arms = ["keep", "enumerate"] + (["smol"] if model else [])
    totals = {arm: model_setup if arm == "smol" else 0 for arm in arms}
    workloads = {}
    for name in ("original", "fib2-O2"):
        rows = workloads[name] = {}
        for arm in arms:
            row = rows[arm] = trial(modules[name], modules["pilot"], fresh_zero, arm, command)
            totals[arm] += row["total_ns"]
        expected = "pilot" if name == "original" and fresh_zero else name
        require(rows["enumerate"]["selected"]["output_sha256"] == digest(modules[expected]),
                "unexpected deterministic result")
        for row in rows.values():
            if selected := row["selected"]:
                selected["checks"] += ["pinned_sha256", "WebAssembly.validate"]
                if selected["pass"] == PASS:
                    selected["checks"] += ["fresh_trace_equal", "dirty_host_difference"]
            row["relative_to_enumeration"] = row["total_ns"] / rows["enumerate"]["total_ns"]
    return {
        "pass": PASS, "fresh_zero": fresh_zero, "trace": trace,
        "fixture_bytes": {k: len(v) for k, v in modules.items()},
        "shared_preflight_ns": ready - start, "model_setup_ns": model_setup,
        "workloads": workloads, "search_ns_including_model_setup": totals,
        "standalone_ns": {k: ready - start + v for k, v in totals.items()},
        "search_relative_to_enumeration": {k: v / totals["enumerate"] for k, v in totals.items()},
        "wall_ns": now() - start,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--fresh-zero", action="store_true",
                        help="assert fresh zero imported memory before instantiation")
    parser.add_argument("--model", action="store_true", help="also rank with pinned SmolLM2")
    args = parser.parse_args()
    try:
        report = compare(args.fresh_zero, args.model)
    except (OSError, ValueError, subprocess.SubprocessError):
        parser.exit(2, "refused: check pinned fixtures, engine and replay\n")
    print(json.dumps(report, sort_keys=True))
    if any(row["error"] for rows in report["workloads"].values() for row in rows.values()):
        parser.exit(1, "incomplete local ranking\n")


if __name__ == "__main__":
    main()
