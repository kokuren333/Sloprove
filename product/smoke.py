"""Offline black-box checks. Run with python3 -B product/smoke.py at repo root."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

from optimize import CLI, MODULES, imports

sys.path.insert(0, str(Path(__file__).resolve().parent / "os"))
import plan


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


def check_rv64(env):
    # Independent RV-I encoding, with x10 = a0 and x11 = a1.
    def word(opcode, rd, funct3, rs1, high):
        bits = opcode | rd << 7 | funct3 << 12 | rs1 << 15 | high << 20
        return bits.to_bytes(4, "little").hex()

    pair = word(0x13, 11, 0, 0, 7) + word(0x33, 10, 2, 10, 11)
    single = word(0x13, 10, 2, 10, 7)
    assert (pair, single) == ("930570003325b500", "13257500")
    original, reduced = dict(hex=pair, fuel=2), dict(hex=single, fuel=1)
    dead = f"rv1:00000001:{pair}:dead:2"
    live = dead.replace("dead", "live")
    good = f"{dead}/{single}:1".encode()
    keep = f"{live}/{pair}:2\n".encode()
    contract = json.loads(Path("product/os/contract.json").read_text(encoding="utf-8"))
    assert contract["fixture"] == dict(task=dead, proposal=good.decode(),
                                       original=original, reference=reduced)
    assert contract["limits"] == dict(task_bytes=len(dead), max_proposals=1,
                                      max_proposal_bytes=len(keep), max_read_bytes=len(keep) + 1,
                                      source_fuel=2, persistent_entries=0)

    def invoke(task=dead, offer=None, *, rollback=False, reason=None,
               selection="reference", expected=reduced, key=None, flags=()):
        args = [*plan.CLI, task, *flags]
        if offer is not None:
            args.append("--proposal")
        if rollback:
            args.append("--rollback")
        proc = subprocess.run(args, env=env, input=offer, capture_output=True, timeout=30)
        code = 2 if expected is None else int(reason is not None)
        matched = None if offer is None or code == 2 else reason in (None, "rollback")
        report = dict(status="refused" if code else "accepted", reason=reason,
                      task=key if code == 2 else task, matched=matched,
                      selection=selection, plan=expected)
        assert proc.returncode == code, (args, proc.returncode, proc.stdout, proc.stderr)
        assert len(proc.stdout.splitlines()) == 1 and json.loads(proc.stdout) == report, (
            args, offer, proc.stdout, report)

    invoke()
    invoke(offer=good)
    invoke(offer=good + b"\n")
    for offer, reason in [
        (good.replace(b"00000001", b"00000002"), "stale_task"),
        (good.replace(b"dead", b"live"), "stale_task"),
        (good.replace(b":2/", b":1/"), "stale_task"),
        (good.replace(b"93057000", b"93056000"), "stale_task"),
        (f"{dead}/{word(0x13, 10, 2, 10, 6)}:1".encode(), "wrong_bytes"),
        (f"{dead}/{word(0x13, 10, 3, 10, 7)}:1".encode(), "wrong_bytes"),
        (f"{dead}/ffffffff:1".encode(), "wrong_bytes"),
        (f"{dead}/{pair}:2".encode(), "wrong_bytes"),
        (good[:-1] + b"0", "wrong_fuel"),
        (good[:-1] + b"2", "wrong_fuel"),
        (good[:-1] + b"3", "over_budget"),
        (b"", "malformed_proposal"),
        (b"--rollback", "malformed_proposal"),
        (good + b"\xff", "malformed_proposal"),
        (good + b"\0", "malformed_proposal"),
        (good + b"\n\n", "malformed_proposal"),
        (good + b":extra", "malformed_proposal"),
        (good[:-1] + b"01", "malformed_proposal"),
        (good * 2, "proposal_too_large"),
    ]:
        invoke(offer=offer, reason=reason)

    invoke(live, selection="original", expected=original)
    invoke(live, keep, selection="original", expected=original)
    invoke(live, keep + b"x", reason="proposal_too_large", selection="original", expected=original)
    invoke(live, good.replace(b"dead", b"live"), reason="wrong_bytes",
           selection="original", expected=original)
    invoke(rollback=True, reason="rollback", selection="rollback", expected=original)
    invoke(offer=good, rollback=True, reason="rollback", selection="rollback", expected=original)
    invoke(offer=b"bad", rollback=True, reason="malformed_proposal",
           selection="rollback", expected=original)
    for task, reason in [
        (dead[:-1] + "3", "over_budget"),
        (dead.replace("93057000", "93056000"), "unsupported_source"),
        (dead.replace("dead", "free"), "malformed_task"),
        (dead.replace("rv1", "rv2"), "malformed_task"),
        (dead.replace("b5", "B5"), "malformed_task"),
        (dead + "0", "task_too_large"),
    ]:
        invoke(task, good, reason=reason, selection="none", expected=None)
    for fuel in "01":
        low = dead[:-1] + fuel
        invoke(low, good, reason="insufficient_fuel", selection="none", expected=None, key=low)
    invoke(flags=("--unknown",), reason="usage", selection="none", expected=None)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("smoke checks require Python assertions")
    with imports(MODULES + plan.RV64) as env, tempfile.TemporaryDirectory(
            dir="product", prefix="smoke-") as tmp:
        check(env, Path(tmp))
        check_rv64(env)
    print("PASS Sloprove Optimizer — 38 -> 36 bytes, result 8192, limits and refusals checked")
    print("PASS Sloprove OS — RV64 threshold, exact proposals, fallback and rollback checked")
