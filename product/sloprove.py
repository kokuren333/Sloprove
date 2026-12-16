"""Offline Sloprove Optimizer v0.1. Only validate caller-supplied Wasm."""

import argparse
import hashlib
import json
import os
import stat
import subprocess
import sys
from contextlib import ExitStack
from pathlib import Path

from wasm_size import LIMITS, Refused, optimize
import watris_gate

VALIDATOR = """
const bytes = require('node:fs').readFileSync(0);
process.stdout.write(WebAssembly.validate(bytes) ? 'valid' : 'invalid');
"""


def validate(module, side):
    proc = subprocess.run(["node", "-e", VALIDATOR], input=module, capture_output=True,
                          env={"PATH": os.environ["PATH"]}, timeout=LIMITS["validation_seconds"])
    if proc.returncode or proc.stdout not in (b"valid", b"invalid"):
        raise OSError("validator unavailable")
    if proc.stdout == b"invalid":
        raise Refused("invalid_" + side)


def read_input(path):
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW), "rb") as src:
        info = os.fstat(src.fileno())
        if not stat.S_ISREG(info.st_mode):
            raise Refused("regular_input_required")
        cap = LIMITS["input_bytes"]
        if info.st_size > cap:
            raise Refused("too_large")
        data = src.read(cap + 1)
        if len(data) > cap or len(data) != info.st_size:
            raise Refused("input_size_changed")
        return data


def write_new(files):
    # Check both destinations before reserving either. Pin each directory
    # and use exclusive creation even if an entry appears after preflight.
    with ExitStack() as stack:
        targets = []
        seen = set()
        for path, data in files:
            directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
            stack.callback(os.close, directory)
            info = os.fstat(directory)
            key = info.st_dev, info.st_ino, path.name
            if key in seen or not path.name:
                raise FileExistsError
            seen.add(key)
            try:
                os.stat(path.name, dir_fd=directory, follow_symlinks=False)
            except FileNotFoundError:
                targets.append((directory, path.name, data))
            else:
                raise FileExistsError
        streams = []
        for directory, name, data in targets:
            fd = os.open(name, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW,
                         0o600, dir_fd=directory)
            streams.append((stack.enter_context(os.fdopen(fd, "wb")), data))
        for stream, data in streams:
            stream.write(data)


def run(args):
    if args.objective != "size":
        raise Refused("speed_evidence_unavailable")
    source = read_input(args.input)
    validate(source, "input")
    output, info, fallback = optimize(source, args.fresh_zero)
    validate(output, "output")
    changed = output != source
    if changed != (fallback is None) or (changed and len(output) >= len(source)):
        raise Refused("inconsistent_proposal")
    proof = None
    scope = "No Lean proof needed for a byte-identical copy."
    if changed:
        reply = watris_gate.check_pair(source, output, args.fresh_zero)
        proof = watris_gate.evidence(reply, source, output, args.fresh_zero)
        scope = ("Watris fixed-layout reconstruction and equal modeled initialization "
                 "under the declared contract. Excludes host freshness, CLI, module "
                 "analysis and full Wasm execution.")
    report = {
        "schema": "sloprove-wasm-v1", "pass": "elide-zero-active-v1",
        "target": args.target, "objective": args.objective,
        "status": "optimized" if changed else "unchanged", "reason": fallback,
        "input_sha256": hashlib.sha256(source).hexdigest(),
        "output_sha256": hashlib.sha256(output).hexdigest(),
        "input_bytes": len(source), "output_bytes": len(output),
        "saved_bytes": len(source) - len(output),
        "assumptions": {"fresh_zero": args.fresh_zero,
                        "requires_fresh_zero": changed,
                        "observe": "core behavior excluding resource costs and binary identity"},
        "checks": {**info, "node_validate_input": True, "node_validate_output": True,
                   "data_count_absent": True, "lean": proof},
        "limits": LIMITS,
        "proof_scope": scope
    }
    encoded = (json.dumps(report, sort_keys=True) + "\n").encode()
    files = [(args.output, output)]
    if args.report:
        files.append((args.report, encoded))
    write_new(files)
    sys.stdout.buffer.write(encoded)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("command", choices=["optimize"])
    parser.add_argument("input", type=Path)
    parser.add_argument("--target", required=True, choices=["wasm"])
    parser.add_argument("--objective", required=True, choices=["size", "speed"])
    parser.add_argument("-o", "--output", required=True, type=Path)
    parser.add_argument("--fresh-zero", action="store_true",
                        help="assert that imported memory starts entirely zero at instantiation")
    parser.add_argument("--report", type=Path, help="also create a new JSON report file")
    args = parser.parse_args()
    try:
        run(args)
        return 0
    except Refused as exc:
        print(json.dumps(dict(status="refused", reason=str(exc))))
        return 1
    except FileExistsError:
        reason = "output_exists"
    except subprocess.TimeoutExpired:
        reason = "validator_timeout"
    except OSError:
        reason = "io_or_node_error"
    print(json.dumps(dict(status="error", reason=reason)))
    return 2


if __name__ == "__main__":
    sys.exit(main())
