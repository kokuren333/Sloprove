"""Black-box CLI checks plus optional, separately pinned upstream replay."""

from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

import sloprove
import watris_gate as gate

from wasm_size import Refused, optimize

HEADER = b"\0asm\x01\0\0\0"
LOCAL = bytes.fromhex("05 03 01 00 01")
IMPORTED = bytes.fromhex("02 08 01 01 61 01 62 02 00 01")
FEATURES = b"\0\x11\x0ftarget_features\0"


def vec(body):
    size = len(body)
    assert size < 16384
    length = bytes([size]) if size < 128 else bytes([128 + size % 128, size // 128])
    return length + body


def active(address, data):
    return b"\0\x41" + address + b"\x0b" + vec(data)


def segments(*rows):
    assert len(rows) < 128
    return b"\x0b" + vec(bytes([len(rows)]) + b"".join(rows))


def invoke(source, output, report=None, fresh=False, reason=None, code=0, objective="size", env=None):
    command = [sys.executable, "-B", "product/sloprove.py", "optimize", source,
               "--target", "wasm", "--objective", objective, "-o", output]
    if fresh:
        command.append("--fresh-zero")
    if report:
        command.extend(["--report", report])
    proc = subprocess.run(command, capture_output=True, timeout=75, env=env)
    assert proc.returncode == code, (proc.returncode, proc.stdout, proc.stderr)
    result = json.loads(proc.stdout)
    assert result["reason"] == reason, result
    if code:
        assert result["status"] == ("refused" if code == 1 else "error")
        return
    if report:
        assert report.read_bytes() == proc.stdout
    assert result["schema"] == "sloprove-wasm-v1" and result["pass"] == "elide-zero-active-v1"
    assert result["status"] == ("unchanged" if reason else "optimized")
    assert result["assumptions"]["fresh_zero"] is fresh
    assert result["checks"]["node_validate_input"] and result["checks"]["node_validate_output"]
    proof = result["checks"]["lean"]
    if reason:
        assert proof is None and result["proof_scope"].startswith("No Lean proof")
    else:
        assert "modeled initialization" in result["proof_scope"]
        assert proof["accepted"] is True and proof["fresh_zero"] is fresh is True
        assert result["assumptions"]["requires_fresh_zero"]
        assert proof["no_passive_reads"] and proof["no_index_uses"]
        assert proof["entry"] == "Recompile.Wasm.Zero.Watris.propose"
        assert proof["theorem"] == "AxiomProofs.Recompile.Wasm.Zero.propose_sound"
        assert proof["snapshot_revision"] == "a86b4196aee71486a633df3231eefb68f76b4834"
        assert proof["closure_sha256"] == "37ce47a33763abcf5addd4f9652a399f0039a32b6453245e3f7d6548e37b04e8"
        assert proof["checker_sha256"] == gate.CHECKER and proof["lean_commit"] == gate.LEAN_COMMIT
        assert proof["limits"] == gate.LIMITS
    for side, path in [("input", source), ("output", output)]:
        data = path.read_bytes()
        if proof:
            assert proof[side + "_sha256"] == result[side + "_sha256"]
        assert result[side + "_bytes"] == len(data)
        assert result[side + "_sha256"] == hashlib.sha256(data).hexdigest()
    assert result["saved_bytes"] == result["input_bytes"] - result["output_bytes"]
    if reason:
        assert source.read_bytes() == output.read_bytes() and result["checks"]["removed"] is None
    else:
        assert result["saved_bytes"] > 0
    return result


def unsupported(source, output, fresh=False):
    # Preserve proposer and validation coverage even where Lean has no byte witness.
    proposed, facts, fallback = optimize(source.read_bytes(), fresh)
    assert fallback is None and len(proposed) < source.stat().st_size
    sloprove.validate(proposed, "output")
    report = output.with_suffix(".json")
    reason = "outside_watris_layout" if fresh else "lean_requires_fresh_zero"
    invoke(source, output, report, fresh, reason, 1)
    assert not output.exists() and not report.exists()
    return proposed, facts


def recheck(source, candidate, report, reason=None, *, fresh=True, env=None):
    args = [sys.executable, "-B", "product/sloprove.py", "verify-report",
            source, candidate, "--report", report]
    if fresh:
        args.append("--fresh-zero")

    def snapshot():
        files = [(p.stat().st_ino, p.stat().st_mtime_ns, p.read_bytes())
                 for p in (source, candidate, report)]
        return files, set(report.parent.iterdir()), set(Path("product").glob("watris-*"))

    before = snapshot()
    proc = subprocess.run(args, capture_output=True, timeout=75, env=env)
    assert snapshot() == before
    assert proc.returncode == (1 if reason else 0), (proc.stdout, proc.stderr)
    result = json.loads(proc.stdout)
    if reason:
        assert result == dict(status="refused", reason=reason), result
    else:
        assert result == dict(status="verified", report=json.loads(report.read_bytes()))


def report_controls(root):
    src, out, report = [root / name for name in ("copy-in.wasm", "copy.wasm", "copy.json")]
    src.write_bytes(HEADER + LOCAL)
    row = invoke(src, out, report, fresh=True, reason="no_data")
    recheck(src, out, report, "optimized_pair_required")
    assert sloprove.matches_report(json.loads(report.read_bytes()), row)
    for key, value in [("input_bytes", True), ("pass", "other"), ("extra", 1),
                       ("proof_scope", ""), ("checks", None)]:
        assert not sloprove.matches_report({**row, key: value}, row)
    for key, value in [("minimum_pages", True), ("node_validate_input", 1), ("segments", False)]:
        changed = dict(row, checks={**row["checks"], key: value})
        assert changed == row and not sloprove.matches_report(changed, row)
    del row["checks"]["lean"]
    assert not sloprove.matches_report(row, json.loads(report.read_bytes()))
    for raw in [b"[]", b"{}{}", b"\xff", b'{"x":NaN}', b'{"x":1.0}', b'{"x":0,"x":1}',
                b'{"a":{"fresh_zero":false,"fresh\\u005fzero":true}}', b"[" * 3000 + b"]" * 3000]:
        report.write_bytes(raw)
        recheck(src, out, report, "invalid_report")
    report.write_bytes(b"{}".ljust(sloprove.REPORT_BYTES + 1))
    recheck(src, out, report, "too_large")
    print("PASS Wasm report — strict types, bounded JSON and unchanged pair refusal")


def watris_report_controls(original, output, report, row):
    recheck(original, output, report)
    recheck(original, output, report, "lean_requires_fresh_zero", fresh=False)
    altered = report.with_name("altered.json")
    raw = report.read_bytes()
    altered.write_bytes(raw.replace(b'"fresh_zero": true',
                                    b'"fresh_zero": false, "fresh_zero": true', 1))
    recheck(original, output, altered, "invalid_report")
    altered.write_bytes(raw.replace(gate.REVISION.encode(), b"0" * 40))
    recheck(original, output, altered, "report_mismatch")

    # A retained payload byte can change without invalidating the Wasm.
    other = output.with_name("other.wasm")
    data = bytearray(output.read_bytes())
    data[2402] ^= 1
    other.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest().encode()
    assert raw.count(row["output_sha256"].encode()) == 2
    altered.write_bytes(raw.replace(row["output_sha256"].encode(), digest))
    recheck(original, other, altered, "candidate_mismatch")
    other.write_bytes(data[:-1])
    recheck(original, other, report, "invalid_output")
    recheck(other, output, report, "invalid_input")
    print("PASS Watris verify-report — independent acceptance, stale revision and rehashed edit")


def synthetic(root):
    src, out, report = [root / name for name in ("test input.wasm", "out.wasm", "report.json")]
    prefix = HEADER + LOCAL
    top = bytes.fromhex("ff ff 03")  # 65535
    zero = active(top, b"\0")
    src.write_bytes(prefix + segments(zero))
    proposed, facts = unsupported(src, root / "sole.wasm")
    assert proposed == prefix and not facts["imported_memory"]

    # Explicit memory index, signed +64, adjacency, multi-byte section size
    # shrinking to one byte, and retention of a trailing custom section.
    prior = active(b"\x3f", b"x")
    final = b"\x02\0" + active(b"\xc0\0", bytes(128))[1:]
    candidate = HEADER + IMPORTED + segments(prior, final) + FEATURES
    src.write_bytes(candidate)
    dst = root / "import.wasm"
    proposed, facts = unsupported(src, dst, fresh=True)
    assert facts["imported_memory"]
    assert proposed == HEADER + IMPORTED + segments(prior) + FEATURES
    assert facts["removed"] == dict(index=1, offset=64, payload_bytes=128,
                                    record_bytes=len(final))
    dst.write_bytes(proposed)
    invoke(dst, root / "unchanged.wasm", reason="no_final_zero_payload")

    many = active(b"\0", b"x") * 127
    src.write_bytes(prefix + b"\x0b" + vec(b"\x80\x01" + many + zero))
    proposed, _ = unsupported(src, root / "many.wasm")
    assert proposed == prefix + b"\x0b" + vec(b"\x7f" + many)

    for data, reason in [
        (candidate, "import_requires_fresh_zero"),
        (prefix + segments(active(top, b"x"), zero), "earlier_write"),
        (prefix + segments(active(b"\x3f", b"xx"), final), "earlier_write"),
        (prefix + segments(active(top, bytes(2))), "outside_minimum_memory"),
        (prefix + segments(active(b"\x7f", b"x"), zero), "outside_minimum_memory"),
        (prefix + segments(b"\x01\x01\0"), "requires_active_memory_zero"),
        (prefix + b"\x0c\x01\x01" + segments(zero), "data_count"),
        (HEADER + b"\x05\x04\x01\x03\x01\x01" + segments(zero), "requires_unshared_memory32"),
        (prefix + segments(zero) + b"\0\x05\x04name", "unsupported_custom_section"),
        (prefix + segments(zero)[:-1], "invalid_input"),
        (prefix + b"\x08\x01\0" + segments(zero), "invalid_input"),  # nonexistent start
        (prefix + FEATURES * 32 + segments(zero), "too_many_sections"),
        (prefix + b"\x0b" + vec(b"\x81\x08" + zero * 1025), "too_many_segments"),
        (bytes(1048577), "too_large"),
    ]:
        src.write_bytes(data)
        invoke(src, out, report, reason=reason, code=1)
        assert not out.exists() and not report.exists() and src.read_bytes() == data

    # Also test parser failures independently of Node's malformed-input check.
    for data, expected in [
        (HEADER + b"\x05\x80\x80\x80\x80\x10", "invalid_leb32"),
        (prefix + segments(active(b"\x80\x80\x80\x80\x08", b"\0")), "invalid_leb32"),
        (prefix + segments(b"\0\x23\0\x0b\x01\0"), "requires_i32_const"),
        (prefix + segments(zero)[:-1], "truncated"),
        (HEADER + IMPORTED + LOCAL + segments(zero), "requires_one_memory"),
    ]:
        try:
            optimize(data, True)
        except Refused as exc:
            assert str(exc) == expected
        else:
            raise AssertionError("unsupported module accepted")

    src.write_bytes(candidate)
    invoke(src, out, report, True, "speed_evidence_unavailable", 1, "speed")
    assert not out.exists() and not report.exists()
    candidate = dst.read_bytes()  # Use an eligible unchanged copy for destination checks.
    src.write_bytes(candidate)
    link = root / "dangling"
    link.symlink_to(out.name)
    for dest, log in [(src, report), (out, src), (out, out), (link, report), (out, link)]:
        invoke(src, dest, log, True, "output_exists", 2)
        assert src.read_bytes() == candidate and link.is_symlink()
        assert not out.exists() and not report.exists()
    print("PASS Wasm size — structural rewrite, unchanged copy, refusals and path protection")


def proof_controls(root):
    src, out, report = [root / name for name in ("frame.wasm", "checked.wasm", "checked.json")]
    # A different valid module and retained payloads, with the same section boundaries.
    def padding(n):
        return b"\0" + vec(vec(b"target_features") + bytes(n))

    prefix = HEADER + IMPORTED + padding(2354)
    first = active(b"\xa0\x33", bytes(range(169)))
    second = active(b"\xd0\x34", b"x" * 56)
    last = active(b"\x90\x35", bytes(272))
    source = prefix + segments(first, second, last) + padding(57)
    candidate = prefix + segments(first, second) + padding(57)
    assert len(source) == 2987 and len(candidate) == 2708
    src.write_bytes(source)

    def refused(reason, **env):
        invoke(src, out, report, True, reason, 1, env=dict(os.environ, **env))
        assert not out.exists() and not report.exists() and src.read_bytes() == source

    missing = root / "missing"
    refused("lean_unavailable", SLOPROVE_WASM_PROOFS=str(missing))
    altered = root / "altered"
    (altered / "AxiomLang").mkdir(parents=True)
    (altered / "AxiomLang/Core.lean").write_bytes(b"-- changed\n")
    refused("lean_source_mismatch", SLOPROVE_WASM_PROOFS=str(altered))

    def fault(reason):
        args = ["sloprove", "optimize", str(src), "--target", "wasm", "--objective", "size",
                "--fresh-zero", "-o", str(out), "--report", str(report)]
        with patch.object(sys, "argv", args), redirect_stdout(StringIO()) as log:
            assert sloprove.main() == 1
        assert json.loads(log.getvalue()) == dict(status="refused", reason=reason)
        assert not out.exists() and not report.exists() and src.read_bytes() == source

    with patch.object(gate, "HERE", root.resolve()):
        fault("lean_unavailable")  # missing wrapper
    for reply in (None, b""):
        with patch.object(gate, "run_lean", return_value=reply):
            fault("lean_evidence_missing")
    header = b"ACCEPT " + gate.CONTRACT.encode() + b"\n"
    for reply in (b"ACCEPT\n", header + source + candidate[:-1],
                  header + source + candidate[:-1] + b"x", header.replace(b"fresh", b"dirty") + source + candidate):
        with patch.object(gate, "run_lean", return_value=reply):
            fault("lean_evidence_mismatch")
    with patch.object(gate, "run_lean", side_effect=subprocess.TimeoutExpired("lean", 60)):
        fault("lean_timeout")
    _, info, _ = optimize(source, True)
    with patch.object(sloprove, "optimize", return_value=(candidate, info, "no_data")):
        fault("inconsistent_proposal")

    if not gate.proof_root().exists() and "SLOPROVE_WASM_PROOFS" not in os.environ:
        refused("lean_unavailable")
        out.write_bytes(candidate)
        report.write_bytes(b'{"checks":{"lean":{"accepted":true}}}')
        recheck(src, out, report, "lean_unavailable")
        print("PASS missing proof closure refused without output")
        return
    tools = root / "node-only"
    tools.mkdir()
    (tools / "node").symlink_to(Path(shutil.which("node")).resolve())
    refused("lean_unavailable", PATH=str(tools.resolve()))
    with patch.object(gate, "LEAN_COMMIT", "0" * 40):
        fault("lean_version_mismatch")
    # Both modules still validate after a retained byte changes. Only the real
    # independent Lean comparison should reject the resulting pair.
    wrong = bytearray(candidate)
    wrong[2402] ^= 1
    with patch.object(sloprove, "optimize", return_value=(bytes(wrong), info, None)):
        fault("lean_rejected")
    invoke(src, out, report, fresh=True)
    assert out.read_bytes() == candidate
    # Order and whitespace may change. A valid row cannot substitute for a checker.
    row = json.loads(report.read_bytes())
    report.write_text(json.dumps(dict(reversed(row.items())), indent=2), encoding="utf-8")
    recheck(src, out, report)
    recheck(src, out, report, "lean_unavailable", env=dict(os.environ, PATH=str(tools.resolve())))
    recheck(src, out, report, "lean_unavailable",
            env=dict(os.environ, SLOPROVE_WASM_PROOFS=str(missing)))
    print("PASS Lean Watris.propose — synthetic pair, changed byte and missing evidence")


def fixtures(root):
    configured = os.environ.get("SLOPROVE_WASM_FIXTURES")
    folder = Path(configured) if configured else Path.home() / "slop-astra" / "wasm-pilot"
    if not configured and not folder.exists():
        print("SKIP optional Watris and LLVM fixtures (set SLOPROVE_WASM_FIXTURES)")
        return
    pins = json.loads(Path("product/wasm_fixtures.json").read_bytes())
    for name, sha in pins["sha256"].items():
        path = folder / (name + ".wasm")
        assert path.is_file() and not path.is_symlink() and path.stat().st_size <= 4096
        assert hashlib.sha256(path.read_bytes()).hexdigest() == sha

    original = folder / "original.wasm"
    output = root / "watris.wasm"
    report = root / "watris.json"
    invoke(original, output, report, reason="import_requires_fresh_zero", code=1)
    assert not output.exists() and not report.exists()
    row = invoke(original, output, report, fresh=True)
    assert (row["input_bytes"], row["output_bytes"]) == (2987, 2708)
    assert row["checks"]["segments"] == 3 and row["checks"]["minimum_pages"] == 1
    assert row["checks"]["removed"] == dict(index=2, offset=6800, payload_bytes=272,
                                            record_bytes=279)
    assert output.read_bytes() == (folder / "pilot.wasm").read_bytes()
    assert row["output_sha256"] == pins["sha256"]["pilot"]
    watris_report_controls(original, output, report, row)
    assert (folder / "normal.wasm").stat().st_size == 2980
    assert (folder / "binaryen.wasm").stat().st_size == 2699
    after_normal, _ = unsupported(folder / "normal.wasm", root / "normal-size.wasm", fresh=True)
    assert len(after_normal) == 2701
    for name, size in [("fib2-O2", 184), ("fib2-Oz", 164), ("fib2-binaryen", 176)]:
        row = invoke(folder / (name + ".wasm"), root / (name + ".wasm"), reason="no_data")
        assert row["output_bytes"] == size

    replay = subprocess.run(["node", "product/wasm_replay.mjs"], check=True,
                            env=dict(PATH=os.environ["PATH"], SLOPROVE_WASM_FIXTURES=str(folder)),
                            stdout=subprocess.PIPE, timeout=20)
    trace = json.loads(replay.stdout)
    assert trace["dirty_detected"] and trace["fib_checks"] == 63
    assert [r["sha256"] for r in trace["runs"]] == pins["trace_sha256"]
    print("PASS Watris 2987 -> 2708, 4096 updates, dirty control and 63 LLVM fib checks")


def check_wasm():
    if not __debug__:
        sys.exit("smoke checks require Python assertions")
    with tempfile.TemporaryDirectory(dir="product", prefix="size-") as tmp:
        synthetic(Path(tmp))
        report_controls(Path(tmp))
        proof_controls(Path(tmp))
        fixtures(Path(tmp))


if __name__ == "__main__":
    check_wasm()
