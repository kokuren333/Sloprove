"""Offline black-box checks. Run with python3 -B product/smoke.py at repo root."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

from optimize import CLI, imports


def module(hex_ops):
    """Frame explicit instruction bytes independently of the Lean emitter."""
    ops = bytes.fromhex(hex_ops)
    header = b"\0asm\x01\0\0\0"
    sections = bytes.fromhex("01 05 01 60 00 01 7f 03 02 01 00 07 05 01 01 66 00 00")
    body = b"\0" + ops + b"\x0b"
    return header + sections + bytes([10, len(body) + 2, 1, len(body)]) + body


LIMITS = dict(max_input_bytes=155, max_stack=3, max_abs=20000, source_fuel=81,
              allow_replacement=True, observe_steps=False)


def check(env, root):
    def invoke(*args, size, code=0, reason=None, output=None, result=None,
               fuel=None, written=False):
        proc = subprocess.run([*CLI, *args], env=env, capture_output=True, text=True)
        assert proc.returncode == code, (args, proc.returncode, proc.stdout, proc.stderr)
        expected = dict(status=["accepted", "refused", "error"][code], reason=reason,
                        input_bytes=size, output_bytes=output, result=result,
                        output_fuel=fuel, written=written, limits=LIMITS)
        assert json.loads(proc.stdout) == expected, (args, proc.stdout, expected)

    src, dst = root / "owned input.wasm", root / "new output.wasm"
    sample = [sys.executable, "-B", "product/sample.py", src]
    subprocess.run(sample, check=True)
    original = module("41 ff 3f 41 01 6a")
    assert src.read_bytes() == original
    invoke(src, size=38, output=36, result=8192, fuel=79)
    assert set(root.iterdir()) == {src}
    invoke(src, "-o", dst, size=38, output=36, result=8192, fuel=79, written=True)
    folded = module("41 80 c0 00")
    assert src.read_bytes() == original and dst.read_bytes() == folded
    again = root / "again.wasm"
    invoke(dst, "-o", again, size=36, output=36, result=8192, fuel=81, written=True)
    assert again.read_bytes() == folded

    for target in [src, dst]:
        invoke(src, "-o", target, size=38, code=2, reason="output_exists")
    assert src.read_bytes() == original and dst.read_bytes() == folded
    assert subprocess.run([*sample[:-1], dst], capture_output=True).returncode != 0
    assert dst.read_bytes() == folded

    longest = module("41 c0 00" + " 41 01 6a" * 40)
    for name, data, expected, value, fuel in [
        ("negative", module("41 78 41 05 6a"), module("41 7d"), -3, 79),
        ("cap", module("41 a0 9c 01"), module("41 a0 9c 01"), 20000, 81),
        ("maximum", longest, module("41 e8 00"), 104, 1),
    ]:
        path = root / (name + ".wasm")
        out = root / (name + "-out.wasm")
        path.write_bytes(data)
        invoke(path, "-o", out, size=len(data), output=len(expected), result=value,
               fuel=fuel, written=True)
        assert out.read_bytes() == expected and path.read_bytes() == data

    assert len(longest) == 155
    refused = root / "refused.wasm"
    for name, data, reason in [
        ("subtract", original[:-2] + b"\x6b\x0b", "unsupported_module"),
        ("padded", module("41 80 00"), "unsupported_module"),
        ("wide-leaf", module("41 80 c0 00 41 01 6a"), "unsupported_module"),
        ("truncated", original[:-1], "unsupported_module"),
        ("oversize", longest + b"\0", "too_large"),
        ("above-cap", module("41 a1 9c 01"), "vm_limits"),
        ("stack", module("41 01 41 02 41 03 41 04 6a 6a 6a"), "vm_limits"),
        # 24573 exceeds the cap before the final addition brings it down to 16381.
        ("peak", module("41 ff 3f 41 ff 3f 6a 41 ff 3f 6a 41 80 40 6a"), "vm_limits"),
    ]:
        path = root / (name + ".wasm")
        path.write_bytes(data)
        invoke(path, "-o", refused, size=len(data), code=1, reason=reason)
        assert not refused.exists() and path.read_bytes() == data

    invoke(refused, size=None, code=2, reason="input_error")
    invoke(root, size=None, code=2, reason="regular_file_required")
    invoke(src, "-o", size=None, code=2, reason="usage")
    invoke(src, "-o", root / "missing" / "out.wasm", size=38, code=2, reason="output_error")
    assert src.read_bytes() == original


if __name__ == "__main__":
    if not __debug__:
        sys.exit("smoke checks require Python assertions")
    with imports() as env, tempfile.TemporaryDirectory(dir="product", prefix="smoke-") as tmp:
        check(env, Path(tmp))
    print("PASS Sloprove Optimizer — 38 -> 36 bytes, result 8192, limits and refusals checked")
