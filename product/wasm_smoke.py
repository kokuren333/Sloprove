"""Black-box CLI checks plus optional, separately pinned upstream replay."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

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


def invoke(source, output, report=None, fresh=False, reason=None, code=0, objective="size"):
    command = [sys.executable, "-B", "product/sloprove.py", "optimize", source,
               "--target", "wasm", "--objective", objective, "-o", output]
    if fresh:
        command.append("--fresh-zero")
    if report:
        command.extend(["--report", report])
    proc = subprocess.run(command, capture_output=True, timeout=15)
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
    assert result["proof_scope"].startswith("No Lean proof")
    for side, path in [("input", source), ("output", output)]:
        data = path.read_bytes()
        assert result[side + "_bytes"] == len(data)
        assert result[side + "_sha256"] == hashlib.sha256(data).hexdigest()
    assert result["saved_bytes"] == result["input_bytes"] - result["output_bytes"]
    if reason:
        assert source.read_bytes() == output.read_bytes() and result["checks"]["removed"] is None
    else:
        assert result["saved_bytes"] > 0
    return result


def synthetic(root):
    src, out, report = [root / name for name in ("test input.wasm", "out.wasm", "report.json")]
    prefix = HEADER + LOCAL
    top = bytes.fromhex("ff ff 03")  # 65535
    zero = active(top, b"\0")
    src.write_bytes(prefix + segments(zero))
    result = invoke(src, root / "sole.wasm")
    assert (root / "sole.wasm").read_bytes() == prefix
    assert not result["assumptions"]["requires_fresh_zero"]

    # Explicit memory index, signed +64, adjacency, multi-byte section size
    # shrinking to one byte, and retention of a trailing custom section.
    prior = active(b"\x3f", b"x")
    final = b"\x02\0" + active(b"\xc0\0", bytes(128))[1:]
    candidate = HEADER + IMPORTED + segments(prior, final) + FEATURES
    src.write_bytes(candidate)
    dst = root / "import.wasm"
    result = invoke(src, dst, root / "import.json", fresh=True)
    assert result["assumptions"]["requires_fresh_zero"]
    assert dst.read_bytes() == HEADER + IMPORTED + segments(prior) + FEATURES
    assert result["checks"]["removed"] == dict(index=1, offset=64, payload_bytes=128,
                                               record_bytes=len(final))
    invoke(dst, root / "unchanged.wasm", reason="no_final_zero_payload")

    many = active(b"\0", b"x") * 127
    src.write_bytes(prefix + b"\x0b" + vec(b"\x80\x01" + many + zero))
    invoke(src, root / "many.wasm")
    assert (root / "many.wasm").read_bytes() == prefix + b"\x0b" + vec(b"\x7f" + many)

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
    link = root / "dangling"
    link.symlink_to(out.name)
    for dest, log in [(src, report), (out, src), (out, out), (link, report), (out, link)]:
        invoke(src, dest, log, True, "output_exists", 2)
        assert src.read_bytes() == candidate and link.is_symlink()
        assert not out.exists() and not report.exists()
    print("PASS Wasm size — structural rewrite, unchanged copy, refusals and path protection")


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
    invoke(original, output, reason="import_requires_fresh_zero", code=1)
    assert not output.exists()
    row = invoke(original, output, root / "watris.json", fresh=True)
    assert (row["input_bytes"], row["output_bytes"]) == (2987, 2708)
    assert row["checks"]["segments"] == 3 and row["checks"]["minimum_pages"] == 1
    assert row["checks"]["removed"] == dict(index=2, offset=6800, payload_bytes=272,
                                            record_bytes=279)
    assert output.read_bytes() == (folder / "pilot.wasm").read_bytes()
    assert row["output_sha256"] == pins["sha256"]["pilot"]
    assert (folder / "normal.wasm").stat().st_size == 2980
    assert (folder / "binaryen.wasm").stat().st_size == 2699
    after_normal = invoke(folder / "normal.wasm", root / "normal-size.wasm", fresh=True)
    assert after_normal["output_bytes"] == 2701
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
        fixtures(Path(tmp))


if __name__ == "__main__":
    check_wasm()
