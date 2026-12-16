"""Offline black-box checks. Run with python3 -B product/smoke.py at repo root."""

import json
import os
import select
import shutil
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
from copy import deepcopy
from io import BytesIO, StringIO
from pathlib import Path
from unittest.mock import patch

import max8
import max8_bench
import max8_native
import max8_trace
from optimize import CLI, MODULES, imports
from wasm_smoke import check_wasm

sys.path.insert(0, str(Path(__file__).resolve().parent / "os"))
import plan
import app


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


def check_predicate_pipes(env, contract, base, trial):
    fixture = contract["fixture"]
    args = [*fixture["args"], "--proposal"]
    line = fixture["proposal"].encode() + b"\n"
    limit = contract["limits"]["intake_deadline_ms"]
    assert limit == app.predicate.INTAKE_MS == 1000

    def held_open(environment):
        reader, writer = os.pipe()
        with os.fdopen(reader, "rb") as source, os.fdopen(writer, "wb", buffering=0) as sink:
            sink.write(line)
            # The writer stays open through process exit. Guard against a blocking regression.
            proc = subprocess.run([sys.executable, "-B", "product/os/app.py", *args],
                                  stdin=source, capture_output=True, env=environment, timeout=90)
            assert os.get_blocking(reader)
            return proc

    proc = held_open(env)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    denied = json.loads(proc.stdout)
    assert denied["status"] == "refused" and denied["reason"] == "proposal_timeout"
    assert denied["matched"] is False and denied["plan"] == base["plan"]
    assert denied["review"] == json.loads(proc.stderr) and not denied["review"]["eligible"]
    assert denied["review"]["source"] is denied["review"]["decoded"] is None
    row = denied["selected"]
    assert row["activations"] == 0 and row["events"] == [] and not row["occupied"]
    assert row["trace"] == base["selected"]["trace"] and row["alerts"] == 4
    assert "".join(t["bits"] for t in row["trace"]) == "111100"
    assert row["units"] == 38 and denied["best_fixed"]["units"] == 37
    # The same timeout with no Lean executable must never yield a plan.
    unavailable = held_open({"PATH": ""})
    assert unavailable.returncode == 2 and not unavailable.stderr
    assert json.loads(unavailable.stdout) == dict(status="refused", reason="reference_unavailable", plan=None)

    def fragmented(parts, interval_ms):
        # Drive a real pipe synchronously at each poll. Control elapsed time to
        # distinguish a single deadline from a timeout renewed by each byte.
        reader, writer = os.pipe()
        with os.fdopen(reader, "rb") as source, os.fdopen(writer, "wb", buffering=0) as sink:
            os.set_blocking(reader, False)
            ready = select.poll()
            fragments = iter([*parts, b""])
            elapsed = 0

            def deliver(wait_ms):
                nonlocal elapsed
                assert wait_ms == limit - elapsed > 0
                elapsed += interval_ms
                chunk = next(fragments)
                if chunk:
                    sink.write(chunk)
                else:
                    sink.close()
                return ready.poll(0)

            with patch.object(select, "poll") as factory, patch.object(
                    app.predicate, "monotonic_ns", lambda: elapsed * 1_000_000):
                factory.return_value.register = ready.register
                factory.return_value.poll = deliver
                report = app.run(args, source, env)
            assert not os.get_blocking(reader)
            return report

    assert fragmented([line[:4], line[4:]], 100) == trial
    trailing = fragmented([line, b"x"], 100)
    assert trailing["reason"] == "malformed_proposal" and trailing["plan"] == base["plan"]
    assert trailing["selected"] == row
    for parts, spacing in [([line[:1], line[1:2], line[2:]], 350),
                           ([line], 500)]:  # EOF exactly at expiry
        assert json.loads(json.dumps(fragmented(parts, spacing))) == denied


def check_failed_retry(env, contract, trial):
    f, limits = contract["fixture"], contract["limits"]
    failure = f["failed_retry"]
    args, good = f["args"], f["proposal"].encode()
    assert limits["max_retries_per_trial"] == 1 and limits["max_mismatches_per_trial"] == 2

    def launch(argv, data):
        previews, output = [], StringIO()
        with redirect_stdout(output):
            code = app.launch(argv, BytesIO(data), preview=previews.append, env=env)
        report = json.loads(output.getvalue())
        assert code == failure["exit"] == 2 and report["plan"] is failure["plan"] is None
        assert report["status"] == "refused"
        return report, previews

    for index, bit in enumerate(f["bits"]):
        flags = ["--veto", str(index), "--fail-retry"]
        report, previews = launch(args + ["--proposal"] + flags, good)
        assert report["reason"] == failure["reason"] == "retry_failed"
        assert report["matched"] is True and report["proposal_error"] is None
        assert report["veto"] == index and previews == [report["review"]] == [trial["review"]]
        row = report["selected"]
        prefix = f["bits"][:index]
        assert row["alerts"] == prefix.count("1")
        assert row["activations"] == 1 and not row["active"] and not row["occupied"]
        assert row["events"] == [["add", 0], ["enable", 0], ["rollback", index],
                                 ["disable", index], ["revert", index], ["refuse", index]]
        blocks = ("compact", "original")
        assert row["mismatches"] == [
            dict(index=index, block=b, before=int(bit), after=1 - int(bit)) for b in blocks]
        assert row["trace"] == trial["selected"]["trace"][:index] + [
            dict(first=index, block=b, bits="", waits=[], veto=True) for b in blocks]
        assert row["attempts"] == index + 2 and row["compact_reuses"] == index
        assert [r["block"] for r in report["fixed"]] == list(blocks)
        for result in [row, *report["fixed"]]:
            costs = result["costs"]
            assert result["alerts"] == row["alerts"] and costs["commits"] == index
            assert costs["dispatch"] == costs["lookup"] == costs["checks"] == costs["yields"] == index + 2
            assert costs["block_steps"] == (2 * (index + 2) if result.get("block") == "original" else index + 3)
            assert costs["recovery"] == 2 and result["units"] == sum(costs.values())
        assert report["best_fixed"] == report["fixed"][0] and report["delta_units"] == index + 5
        if index == f["veto"]:
            assert flags == failure["flags"] and prefix == failure["bits"] == "111"
            assert row["alerts"] == failure["alerts"] == 3 and row["attempts"] == failure["attempts"] == 5
            assert row["units"] == failure["units"] == 40
            assert report["best_fixed"]["units"] == failure["best_fixed_units"] == 32

    # A rejected proposal cannot hide a failed fallback or acquire the slot.
    for flags, data, error in [([], b"", None), (["--proposal"], good[:-1] + b"8", "wrong_threshold")]:
        report, previews = launch(args + flags + failure["flags"], data)
        assert report["reason"] == "retry_failed" and report["proposal_error"] == error
        assert not previews[0]["eligible"] and report["selected"]["activations"] == 0
        assert report["selected"]["events"] == [["rollback", 3], ["refuse", 3]]
        assert report["selected"]["trace"] == trial["selected"]["trace"][:3] + [
            dict(first=3, block=b, bits="", waits=[], veto=True) for b in ("compact", "original")]

    # Only the caller can select this p1 fixture, after one in-range veto.
    coop = args[1:] + ["1", "1", "000000"]
    for argv, error in [(args + ["--fail-retry"], "usage"),
                        (args + ["--veto", "6", "--fail-retry"], "invalid_veto"),
                        (args + failure["flags"] + ["--fail-retry"], "usage"),
                        (coop + failure["flags"], "usage")]:
        report, previews = launch(argv, b"")
        assert report["reason"] == error and not previews and "selected" not in report


def check_predicate(env):
    contract = json.loads(Path("product/os/os1.json").read_text(encoding="utf-8"))["predicate"]
    f, limits = contract["fixture"], contract["limits"]
    args, good = f["args"], f["proposal"].encode()
    assert args == ["predicate", "00000001", "7", "-8,-1,0,6,7,8"]
    assert good == b"p1:00000001:x<7" and app.predicate.MAX_BYTES == limits["max_proposal_bytes"] == 18

    class Fragmented(BytesIO):
        def read(self, size):
            assert 0 < size <= limits["max_read_bytes"] - self.tell()
            return super().read(1)

    def invoke(data=None, *, pin=args, reason=None, veto=None):
        source = Fragmented(data if data is not None else b"ignored")
        flags = ["--proposal"] if data is not None else []
        if veto is not None:
            flags += ["--veto", str(veto)]
        previews = []
        report = app.run(pin + flags, source, env, preview=previews.append)
        assert source.tell() == (0 if data is None else min(19, len(data)))
        eligible = data is not None and reason in (None, "rollback")
        assert report["status"] == ("refused" if reason else "accepted")
        assert report["matched"] is (eligible if data is not None else None)
        assert report["reason"] == reason
        review, row = report["review"], report["selected"]
        assert previews == [review] and review["eligible"] is eligible
        assert review["version"] == "p1" and review["generation"] == pin[1]
        assert review["input"] == "x : Int (signed i32)" and review["slot"] == 0
        assert review["allowed_effects"] == limits["allowed_effects"] == []
        assert review["policy"] == dict(version="os1", batch=1, scratch="dead", fresh=True)
        assert review["intent"] == dict(predicate=f"x < {pin[2]}", result="Bool",
                                        mask=f"if x < {pin[2]} then 1 else 0", mask_result="Int")
        if eligible:
            assert review["decoded"] == review["intent"]
            assert review["source"].encode() == data.rstrip(b"\n")
        elif reason != "wrong_threshold":
            assert review["decoded"] is review["source"] is None
        if pin[2] == "7":
            assert review["vm_bits"] == 39
            assert review["original"] == f["original"] and review["compact"] == f["compact"]
        assert report["plan"] == dict(version="os1", generation=pin[1], app="COUNT_LT",
                                      threshold=int(pin[2]), batch=1,
                                      policy="COOP" if eligible and veto is None else "FIXED",
                                      block=review["compact" if veto is None else "original"])
        expected = "".join(str(int(int(x) < int(pin[2]))) for x in pin[3].split(","))
        assert [(t["first"], t["bits"]) for t in row["trace"] if t["bits"]] == list(enumerate(expected))
        assert row["costs"]["commits"] == len(expected) and row["alerts"] == expected.count("1")
        assert row["attempts"] == len(expected) + int(veto is not None)
        assert not row["active"] and not row["occupied"] and row["activations"] == int(eligible)
        assert report["best_fixed"]["block"] == "compact" and len(report["fixed"]) == 2
        return report

    base = invoke()
    trial = invoke(good + b"\n")
    assert trial["review"]["decoded"]["predicate"] == "x < 7"
    assert trial["plan"]["block"] == dict(hex="13257500", fuel=1)
    assert type(trial["plan"]["block"]["fuel"]) is int
    assert trial["selected"]["costs"]["commits"] == 6
    assert trial["selected"]["alerts"] == f["alerts"] == 4
    assert "".join(t["bits"] for t in trial["selected"]["trace"]) == f["bits"] == "111100"
    assert trial["selected"]["units"] == 48 and trial["best_fixed"]["units"] == base["selected"]["units"] == 37
    check_predicate_pipes(env, contract, base, trial)
    for reason, offer in f["refusals"].items():
        denied = invoke(offer.encode(), reason=reason)
        assert denied["plan"] == base["plan"] and denied["selected"]["events"] == []
        assert denied["selected"]["trace"] == base["selected"]["trace"]
    # Every supplied sample agrees. Witness 7 distinguishes the two requirements.
    wrong = invoke(b"p1:00000001:x<8", pin=args[:3] + ["-8,-1,0,6,8,9"], reason="wrong_threshold")
    assert wrong["review"]["decoded"]["predicate"] == "x < 8"
    assert wrong["review"]["counterexample"] == dict(x=7, intent=False, proposed=True)
    assert wrong["selected"]["alerts"] == 4
    for bad in [b"", b"\xff", b"p2:00000001:x<7", b"13257500", good + b"\n\n",
                good + b"\0", good[:-1] + b"07", good[:-1] + b"-0", good[:-3] + b"(x<7)",
                good[:-3] + b"y<7", good + b":io"]:
        invoke(bad, reason="malformed_proposal")
    invoke(good + b"\n" + b"x" * 100, reason="proposal_too_large")
    vetoed = invoke(good, veto=f["veto"], reason="rollback")
    row = vetoed["selected"]
    assert row["events"] == [["add", 0], ["enable", 0], ["rollback", 3], ["disable", 3], ["revert", 3]]
    assert row["trace"][3] == dict(first=3, bits="", waits=[], veto=True, block="compact")
    assert row["trace"][4] == dict(first=3, bits="1", waits=[], veto=False, block="original")
    assert row["costs"]["recovery"] == 1 and row["costs"]["block_steps"] == 10
    assert row["units"] == 54 and vetoed["best_fixed"]["units"] == 46
    check_failed_retry(env, contract, trial)
    assert invoke(good) == trial
    edge = args[:2] + ["-64", ",".join(["-2147483648", "-65", "-64", "2147483647"] * 16)]
    full = invoke(b"p1:00000001:x<-64\n", pin=edge, veto=63, reason="rollback")
    assert full["review"]["vm_bits"] == limits["max_vm_bits"] == 96
    assert full["selected"]["attempts"] == limits["max_attempts_per_trial"] == 65

    pin, _, _ = app.requirement(args)
    offer = app.predicate.proposal(pin, BytesIO(good))
    blocks = app.checked_blocks(pin, offer, env, pure=True)
    for broken in [dict(blocks, compact=f["original"]), dict(blocks, original=f["compact"]),
                   dict(blocks, source="p2:00000001:x<7"), dict(blocks, compact_bits=[1] * 6),
                   dict(blocks, pair_bits=blocks["pair_bits"][:-1]),
                   dict(blocks, compact_bits=blocks["compact_bits"] + [0]),
                   dict(blocks, matched=1), dict(blocks, vm_bits=39.0),
                   dict(blocks, compact=dict(f["compact"], extra=1)),
                   dict(blocks, compact=dict(f["compact"], fuel=2))]:
        try:
            app.predicate.review(pin, offer, broken)
        except ValueError as error:
            assert str(error) == "inconsistent_reference"
        else:
            raise AssertionError("changed binding accepted")
    # A mutation during preview must abort before the first simulated activation.
    try:
        app.run(args + ["--proposal"], BytesIO(good), env,
                preview=lambda review: review["allowed_effects"].append("io"))
    except ValueError as error:
        assert str(error) == "inconsistent_review"
    else:
        raise AssertionError("changed policy accepted")

    # Keep a handle to the actual Lean artifact while the review is visible.
    # Each substitution preserves ordinary Python equality, even inside a dict.
    for field, reason in [("fuel", "inconsistent_reference"), ("bit", "inconsistent_reference"),
                          ("review_fuel", "inconsistent_review"),
                          ("eligible", "inconsistent_review")]:
        artifact = deepcopy(blocks)
        output = StringIO()
        previews = []

        def change_type(review):
            previews.append(deepcopy(review))
            if field == "fuel":
                artifact["compact"]["fuel"] = True
            elif field == "bit":
                artifact["compact_bits"][0] = 1.0
            elif field == "review_fuel":
                review["compact"]["fuel"] = True
            else:
                review["eligible"] = 1
            assert artifact == blocks and review == trial["review"]

        with patch.object(app, "checked_blocks", return_value=artifact), redirect_stdout(output), patch.object(
                app.schedule, "compare", wraps=app.schedule.compare) as compare:
            code = app.launch(args + ["--proposal"], BytesIO(good), env=env, preview=change_type)
        assert previews == [trial["review"]]
        compare.assert_not_called()
        assert code == 2 and json.loads(output.getvalue()) == dict(status="refused", reason=reason, plan=None)
        assert invoke(good) == trial


def check_predicate_roll(env):
    contract = json.loads(Path("product/os/os1.json").read_text(encoding="utf-8"))
    profile = contract["predicate_roll"]
    f, limits = profile["fixture"], profile["limits"]
    args, good = f["args"], f["proposal"].encode()
    assert args == ["predicate-roll", "00000004", "7", "6,6,7,7,7,7,7,7,7,7,6,6", "0,2,4"]
    assert good == b"p1:00000004:x<7" and f["counts"] == [2, 0, 2]
    for name in ("predicate", "roll"):
        for key, limit in contract[name]["limits"].items():
            if key in limits and key != "max_fixed_rows":
                assert limit == limits[key]

    def launch(data=None, flags=(), pin=args, code=0, reason=None, change=None):
        previews, output = [], StringIO()

        def preview(review):
            previews.append(deepcopy(review))
            if change:
                change(review)

        argv = pin + ([] if data is None else ["--proposal"]) + list(flags)
        with redirect_stdout(output):
            result = app.launch(argv, BytesIO(data or b""), env=env, preview=preview)
        report = json.loads(output.getvalue())
        assert result == code and report["reason"] == reason
        assert report["status"] == ("refused" if code else "accepted")
        assert (report["plan"] is None) == (code == 2)
        if "selected" not in report:
            assert code == 2 and "review" not in report
            return report
        review = report["review"]
        assert previews == [review] and review["allowed_effects"] == []
        assert review["input"] == "x : Int (signed i32)" and review["slot"] == 0
        assert review["intent"] == dict(predicate="x < 7", result="Bool",
                                        mask="if x < 7 then 1 else 0", mask_result="Int")
        assert review["vm_bits"] == 39 and review["policy"]["width"] == 8
        assert review["policy"]["starts"] == report["intent"]["starts"]
        assert review["original"] == dict(hex="930570003325b500", fuel=2)
        assert review["compact"] == dict(hex="13257500", fuel=1)
        assert len(report["fixed"]) == limits["max_fixed_rows"] == 6
        best = min(report["fixed"], key=lambda row: row["units"])
        assert best == report["best_fixed"]
        assert report["delta_units"] == report["selected"]["units"] - best["units"]
        return report

    base = launch()
    direct = dict(version="os1", generation="00000004", app="COUNT_LT", threshold=7,
                  block=base["review"]["compact"], policy="DIRECT", width=8)
    assert base["plan"] == direct and base["matched"] is None
    assert base["selected"] == base["fixed"][0] and base["selected"]["counts"] == f["counts"]
    trial = launch(good + b"\n")
    review = trial["review"]
    assert review["eligible"] and review["decoded"] == review["intent"]
    assert review["source"] == good.decode() and trial["matched"] is True
    assert review["policy"] == dict(version="os1", scratch="dead", fresh=True, mode="ROLL",
                                    width=8, starts=[0, 2, 4], max_reuse_stride=2,
                                    controls=[[0, "add"], [0, "enable"], [3, "revert"]])
    assert trial["plan"] == dict(direct, policy="ROLL") and trial["fixed"] == base["fixed"]
    row = trial["selected"]
    assert [r["calls"] for r in row["trace"]] == [8, 4, 4]
    assert row["counts"] == f["counts"] and row["mismatches"] == [] and row["attempts"] == 3
    assert row["events"] == [["add", 0], ["enable", 0], ["revert", 3]]
    assert row["units"] == 171 and trial["delta_units"] == 5
    assert [r["units"] for r in trial["fixed"]] == [184, 190, 208, 214, 166, 182]

    for data, reason in [(b"", "malformed_proposal"), (good + b":8", "malformed_proposal"),
                         (good + b"1234", "proposal_too_large"),
                         (b"p1:00000005:x<7", "stale_generation"),
                         (good[:-1] + b"64", "unsupported_threshold"),
                         (good[:-1] + b"8", "wrong_threshold")]:
        denied = launch(data, code=1, reason=reason)
        assert denied["plan"] == direct and denied["matched"] is False
        assert denied["selected"]["trace"] == base["selected"]["trace"]
        assert denied["selected"]["activations"] == 0 and denied["selected"]["counts"] == f["counts"]
        assert denied["review"]["policy"]["mode"] == "DIRECT" and not denied["review"]["eligible"]
        if reason == "wrong_threshold":
            assert denied["review"]["counterexample"] == dict(x=7, intent=False, proposed=True)
        else:
            assert denied["review"]["decoded"] is None

    # Same counts for both cuts on these inputs. Exact intent must still win.
    same = launch(good[:-1] + b"8", pin=args[:3] + ["1,2,3,4,5,6,8,9", "all"],
                  code=1, reason="wrong_threshold")
    assert same["plan"] == direct and same["selected"]["counts"] == [6]
    failure = f["failed_retry"]
    assert f["veto"] == 2 and failure["exit"] == 2 and failure["plan"] is None
    assert failure["reason"] == "retry_failed" and failure["attempts"] == 4
    for index, count in enumerate(f["counts"]):
        flags = ["--veto", str(index)]
        recovered = launch(good, flags, code=1, reason="rollback")
        terminal = launch(good, flags + ["--fail-retry"], code=2, reason="retry_failed")
        assert recovered["plan"] == dict(direct, block=review["original"])
        assert recovered["review"] == terminal["review"] == review
        for report, failed in [(recovered, False), (terminal, True)]:
            end = index if failed else 3
            selected = report["selected"]
            assert selected["events"] == [["add", 0], ["enable", 0], ["rollback", index],
                                           ["revert", index]] + ([["refuse", index]] if failed else [])
            assert selected["costs"]["stores"] == index
            for result in [selected, *report["fixed"]]:
                costs = result["costs"]
                assert result["counts"] == f["counts"][:end] and not result["occupied"] and not result["active"]
                assert result["retry"] == dict(tick=index, start=2 * index, block="original")
                assert result["mismatches"] == [
                    dict(start=2 * index, block=b, before=count, after=count ^ 1)
                    for b in ([result["block"], "original"] if failed else [result["block"]])]
                trace = result["trace"]
                assert [r["start"] for r in trace] == [0, 2, 4][:end + failed]
                assert all(r["mode"] == "direct" and r["block"] == "original" for r in trace[index+1:])
                attempts = len(trace) + 1
                assert costs["checks"] == costs["lookup"] == result["attempts"] == attempts
                assert costs["dispatch"] == len(trace) and costs["recovery"] == 1 + failed
                assert costs["commits"] == costs["yields"] == end
                assert costs["loads"] == costs["arithmetic"] == 8 * attempts + 8 + sum(r["calls"] for r in trace)
                assert costs["block_steps"] == 16 * attempts + 16 + sum(
                    r["calls"] * (1 if r["block"] == "compact" else 2) for r in trace)
                assert result["units"] == sum(costs.values())
        if index == f["veto"]:
            assert flags + ["--fail-retry"] == failure["flags"]
            assert recovered["selected"]["units"] == 237 and recovered["delta_units"] == 5
            assert terminal["selected"]["counts"] == failure["counts"] == [2, 0]
            assert terminal["selected"]["units"] == failure["units"] == 236
            assert terminal["best_fixed"]["units"] == failure["best_fixed_units"] == 231
    for data, reason in [(None, None), (good[:-1] + b"8", "wrong_threshold")]:
        stopped = launch(data, failure["flags"], code=2, reason="retry_failed")
        assert stopped["proposal_error"] == reason and stopped["selected"]["counts"] == [2, 0]
        assert stopped["selected"]["events"] == [["rollback", 2], ["refuse", 2]]

    for pin, reason in [(args[:-1] + ["0,5"], "invalid_starts"),
                        (args[:2] + ["8"] + args[3:], "unsupported_threshold"),
                        (args[:3] + ["1,2,3,4,5,6,7", "all"], "invalid_stream"),
                        (args + ["--veto", "3", "--fail-retry"], "invalid_veto"),
                        (args + ["--fail-retry"], "usage"),
                        (contract["roll"]["stride_two"]["args"] + failure["flags"], "usage")]:
        assert "selected" not in launch(pin=pin, code=2, reason=reason)

    pin, _, _ = app.requirement(args)
    offer = app.predicate.proposal(pin, BytesIO(good))
    blocks = app.checked_blocks(pin, offer, env, pure=True)
    assert blocks["counts"] == [2, 1, 0, 1, 2]
    with patch.object(app.roll, "compare", wraps=app.roll.compare) as compare:
        launch(good, code=2, reason="inconsistent_review",
               change=lambda review: review["policy"]["starts"].reverse())
        with patch.object(app, "checked_blocks", return_value=blocks):
            # Even an unrequested window must retain the exact checked type.
            launch(good, code=2, reason="inconsistent_reference",
                   change=lambda review: blocks["counts"].__setitem__(1, True))
        compare.assert_not_called()
    assert launch(good) == trial
    edge = args[:3] + [",".join(["-2147483648", "2147483647"] * 32), "all"]
    last = launch(good, ["--veto", "56", "--fail-retry"], edge, code=2, reason="retry_failed")
    assert last["selected"]["counts"] == [4] * 56
    assert last["selected"]["attempts"] == limits["max_attempts"] == 58
    assert last["fixed"][2]["costs"]["block_steps"] == limits["max_block_steps"] == 1856


def check_app(env):
    fixture = json.loads(Path("product/os/os1.json").read_text(encoding="utf-8"))
    f = fixture["fixture"]
    args = ["00000001", "7", "-8,-1,0,6,7,8", "4", "2", "110000"]
    good = b"os1:00000001:COUNT_LT:7:COOP:4"
    assert f["proposal"] == good.decode()
    assert fixture["limits"]["max_proposal_bytes"] == app.MAX_OFFER == 33

    def invoke(offer=None, *, pin=args, veto=None, reason=None):
        source = BytesIO(offer if offer is not None else b"ignored")
        flags = ["--proposal"] if offer is not None else []
        if veto is not None:
            flags += ["--veto", str(veto)]
        report = app.run(pin + flags, source, env)
        assert source.tell() == (0 if offer is None else min(len(offer), 34))
        assert report["reason"] == reason and report["veto"] == veto
        assert report["status"] == ("refused" if reason else "accepted")
        assert report["matched"] == (None if offer is None else reason in (None, "rollback"))
        row = report["selected"]
        assert not row["active"] and not row["occupied"]
        assert row["final_batch"] == min(int(pin[3]), int(pin[4]))
        samples = list(map(int, pin[2].split(",")))
        expected = "".join("1" if x < int(pin[1]) else "0" for x in samples)
        bits = ""
        waits = []
        for event in row["trace"]:
            assert event["first"] == len(bits)
            bits += event["bits"]
            if event["veto"]:
                assert len(bits) == veto
            waits.extend(event["waits"])
        assert bits == expected
        assert len(waits) == pin[5].count("1") and all(1 <= w <= int(pin[4]) for w in waits)
        assert row["max_wait"] == max(waits, default=0)
        assert row["attempts"] == len(bits) + int(veto is not None)
        assert row["costs"]["checks"] == row["attempts"]
        assert row["costs"]["dispatch"] == row["costs"]["yields"] == len(row["trace"])
        best = min(report["fixed"], key=lambda r: r["units"])
        assert report["best_fixed"] == best
        assert report["delta_units"] == row["units"] - best["units"]
        for result in [row, *report["fixed"]]:
            assert result["alerts"] == expected.count("1")
            assert result["max_wait"] <= int(pin[4])
            assert result["costs"]["commits"] == len(bits)
            assert result["costs"]["service"] == len(waits)
            assert result["units"] == sum(result["costs"].values())
        return report

    base = invoke()
    assert base["selected"]["units"] == 30 and base["selected"]["events"] == []
    assert base["plan"]["policy"] == "FIXED" and base["plan"]["batch"] == 2
    trial = invoke(good + b"\n")
    assert json.loads(json.dumps(trial["intent"])) == f["intent"]
    assert trial["plan"] == f["plan"]
    row = trial["selected"]
    assert row["alerts"] == f["alerts"] == 4 and f["bits"] == "111100"
    assert [t["bits"] for t in row["trace"]] == ["11", "1100"]
    assert row["events"] == [["add", 0], ["enable", 0], ["disable", 6], ["revert", 6]]
    assert row["activations"] == row["compact_reuses"] == 1
    assert row["units"] == 38 and trial["fixed"] == base["fixed"]
    assert [(r["batch"], r["units"]) for r in trial["fixed"]] == [
        (1, 39), (2, 30), (1, 45), (2, 36)]
    for reason, offer in f["refusals"].items():
        refused = invoke(offer.encode(), reason=reason)
        assert refused["plan"] == base["plan"]
        assert refused["selected"]["trace"] == base["selected"]["trace"]
        assert refused["selected"]["events"] == [] and refused["selected"]["units"] == 31
    for bad in [b"", b"\xff", good + b"\0", good + b"\n\n", good.replace(b"os1", b"os2"),
                good.replace(b"COOP", b"CODE"), good.replace(b":7:", b":07:")]:
        invoke(bad, reason="malformed_proposal")
    # Even identical bits on this stream do not authorize a different requirement.
    invoke(good.replace(b":7:", b":8:"), pin=args[:2] + ["1,2,3,4,5,6"] + args[3:],
           reason="wrong_threshold")
    invoke(good.replace(b":7:", b":64:"), reason="unsupported_threshold")
    for veto in range(6):
        rejected = invoke(good, veto=veto, reason="rollback")
        assert rejected["plan"] == dict(base["plan"], block=dict(hex="930570003325b500", fuel=2))
        row = rejected["selected"]
        assert row["events"][2:] == [["rollback", veto], ["disable", veto], ["revert", veto]]
        assert row["costs"]["block_steps"] == veto + 1 + 2 * (6 - veto)
        assert row["costs"]["recovery"] == 1
        assert row["trace"][-1]["block"] == "original"
        if veto == 3:
            assert row["units"] == 47 and rejected["best_fixed"]["units"] == 39
    invoke(b"bad", veto=0, reason="malformed_proposal")

    limit = b"os1:00000001:COUNT_LT:-64:COOP:8\n"
    assert len(limit) == 33
    edge = ["00000001", "-64", "-2147483648,-65,-64,2147483647", "8", "1", "0000"]
    assert len(invoke(limit, pin=edge)["fixed"]) == 16
    invoke(limit + b"x" * 100, pin=edge, reason="proposal_too_large")
    # A later arrival can allow three calls even when a two-call batch fails.
    late = invoke(good, pin=args[:4] + ["1", "001000"])
    assert [r["batch"] for r in late["fixed"]] == [1, 3, 1, 3]
    assert late["best_fixed"]["batch"] == 3
    for position, value, reason in [
        (0, "0000000A", "invalid_generation"), (1, "-65", "unsupported_threshold"),
        (2, "2147483648,0,0,0,0,0", "invalid_sample"), (2, "0," * 64 + "0", "invalid_stream"),
        (3, "9", "invalid_batch"), (4, "0", "invalid_delay"), (5, "11", "invalid_stream"),
        (5, "11000x", "invalid_stream"),
    ]:
        pin = args.copy()
        pin[position] = value
        try:
            invoke(good, pin=pin)
        except ValueError as error:
            assert str(error) == reason
        else:
            raise AssertionError(pin)

    # Change the service bound under alternating equal work and app-only bursts.
    for delay, units, fixed in [("1", 402, 417), ("2", 354, 321)]:
        pin = ["00000002", "63", ",".join(["-2147483648"] * 64), "8", delay, "1111111100000000" * 4]
        report = invoke(b"os1:00000002:COUNT_LT:63:COOP:8", pin=pin)
        assert report["selected"]["units"] == units and report["best_fixed"]["units"] == fixed
        assert report["selected"]["costs"]["block_steps"] == 64


def check_fair(env):
    contract = json.loads(Path("product/os/os1.json").read_text(encoding="utf-8"))["fair"]
    f = contract["fixture"]
    args = f["args"]
    good = b"os1:00000002:COUNT_LT:7:FAIR:2"
    assert good.decode() == f["proposal"]
    assert contract["grants_by_peer_depth_0_1_2plus"] == [4, 1, 2]

    def audit(row, pin, veto):
        # Reconstruct ready depths and waits from absolute publication times.
        releases = {j: [at for at, job, n in pin["arrivals"] if job == j for _ in range(n)]
                    for j in "AB"}
        bits = dict(A="", B="")
        last = dict(A=0, B=0)
        tick = peak = steps = 0
        retry = None
        turn = "A"
        for grant in row["trace"]:
            job = grant["job"]
            peer = "B" if job == "A" else "A"
            depth = {j: sum(t <= tick for t in releases[j]) - len(bits[j]) for j in "AB"}
            assert depth[job] > 0 and (job == turn or not depth[turn])
            turn = peer
            assert grant["peer"] == depth[peer] and grant["first"] == len(bits[job])
            quantum = row.get("batch", 2) if retry is None else 2
            if grant["state"] == "active":
                assert retry is None and "batch" not in row
                quantum = (4, 1, 2)[min(2, depth[peer])]
            assert 0 < len(grant["bits"]) <= grant["grant"] == quantum
            pair = retry is not None or row.get("block") == "original"
            assert grant["block"] == ("original" if pair else "compact")
            for bit in grant["bits"]:
                index = len(bits[job])
                assert releases[job][index] <= tick
                steps += 2 if pair else 1
                if veto == f"{job}:{index}":
                    assert retry is None and grant["veto"] == index
                    retry = dict(job=job, index=index, tick=tick, block="original")
                    steps += 2
                tick += 1
                bits[job] += bit
                last[job] = tick
                if len(bits[peer]) < len(releases[peer]):
                    since = max(last[peer], releases[peer][len(bits[peer])])
                    peak = max(peak, tick - since)
        expected = "".join(str(int(x < 7)) for x in pin["samples"])
        assert bits == dict(A=expected, B=expected)
        assert row["alerts"] == {j: expected.count("1") for j in "AB"}
        assert row["retry"] == retry and (retry is None) == (veto is None)
        assert row["max_wait"] == peak <= 2 and not row["occupied"] and not row["active"]
        c = row["costs"]
        assert c["checks"] == row["attempts"] == tick + int(veto is not None)
        assert c["commits"] == c["polls"] == tick and c["block_steps"] == steps
        assert c["arrivals"] == len(pin["arrivals"]) and c["recovery"] == int(veto is not None)
        assert c["dispatch"] == c["yields"] == len(row["trace"])
        assert c["lookup"] == c["dispatch"] + c["recovery"]
        assert c["lifecycle"] + c["recovery"] == len(row["events"])
        assert row["units"] == sum(c.values())

    def invoke(offer=None, *, pin=args, veto=None, reason=None):
        source = BytesIO(b"ignored" if offer is None else offer)
        flags = [] if offer is None else ["--proposal"]
        if veto is not None:
            flags += ["--veto", veto]
        report = app.run(pin + flags, source, env)
        assert source.tell() == (0 if offer is None else min(len(offer), 34))
        assert report["reason"] == reason and report["status"] == ("refused" if reason else "accepted")
        assert report["matched"] == (None if offer is None else reason in (None, "rollback"))
        assert [(r["block"], r["batch"]) for r in report["fixed"]] == [
            (b, q) for b in ("compact", "original") for q in range(1, 5)]
        for row in [report["selected"], *report["fixed"]]:
            audit(row, report["intent"], veto)
        best = min(report["fixed"], key=lambda r: r["units"])
        assert report["best_fixed"] == best
        assert report["delta_units"] == report["selected"]["units"] - best["units"]
        return report

    base = invoke()
    assert base["selected"]["events"] == [] and base["selected"]["units"] == 71
    assert base["plan"]["policy"] == "FIXED" and base["plan"]["batch"] == 2
    trial = invoke(good + b"\n")
    row = trial["selected"]
    assert trial["plan"] == f["plan"] and trial["fixed"] == base["fixed"]
    assert row["alerts"] == f["alerts"] and row["activations"] == 2
    assert row["events"] == [["add", 0], ["enable", 1], ["disable", 2], ["enable", 3], ["revert", 9]]
    assert [g["state"] for g in row["trace"]] == ["staged", "active", "staged"] + ["active"] * 4 + ["empty"] * 2
    assert [g["grant"] for g in row["trace"]] == [2, 4, 2, 1, 2, 4, 2, 2, 2]
    assert row["guard_stops"] == 1 and row["units"] == 91 and trial["delta_units"] == 26
    assert trial["best_fixed"]["batch"] == 4
    for reason, offer in f["refusals"].items():
        refused = invoke(offer.encode(), reason=reason)
        assert refused["plan"] == base["plan"] and refused["selected"]["events"] == []
        assert refused["selected"]["trace"] == base["selected"]["trace"]
    invoke(good + b"x" * 99, reason="proposal_too_large")
    invoke(good + b"\x00", reason="malformed_proposal")
    invoke(good.replace(b":7:", b":8:"), pin=args[:3] + ["1,2,3,4,5,6"] + args[4:],
           reason="wrong_threshold")
    for job in "AB":
        for i in range(6):
            veto = f"{job}:{i}"
            failed = invoke(good, veto=veto, reason="rollback")
            assert failed["plan"] == dict(base["plan"], block=dict(hex="930570003325b500", fuel=2))
            if veto == f["veto"]:
                recovery = failed["selected"]
                assert recovery["retry"]["tick"] == f["retry_tick"] == 4
                assert recovery["events"] == row["events"][:-1] + [["rollback", 4], ["revert", 4]]
                assert recovery["units"] == 101 and failed["delta_units"] == 20
    invoke(b"bad", veto="B:5", reason="malformed_proposal")
    staged = invoke(good, pin=args[:-1] + ["0add,12revert"])["selected"]
    assert staged["activations"] == 0 and staged["costs"]["decisions"] == 0
    assert all(g["state"] == "staged" for g in staged["trace"])
    # Four samples finish on each full grant, including the last release.
    tail = invoke(good, pin=args[:3] + ["-1,0,7,8", "0B4,4A4", "0add,0enable,8revert"])
    assert [(g["job"], g["bits"]) for g in tail["selected"]["trace"]] == [("B", "1100"), ("A", "1100")]
    full = invoke(good, pin=args[:3] + [",".join(["-2147483648"] * 64), "0A64,0B64",
                                        "0add,0enable,128revert"], veto="B:63", reason="rollback")
    assert full["selected"]["attempts"] == contract["limits"]["max_attempts"] == 129
    assert full["fixed"][-1]["costs"]["block_steps"] == contract["limits"]["max_block_steps"] == 258
    for pos, value, reason in [
        (2, "8", "unsupported_threshold"), (4, "1A6,6B6", "invalid_arrivals"),
        (4, "0A6,7B6", "invalid_arrivals"), (4, "0A6,0B5", "invalid_arrivals"),
        (4, "0A6,2B3,1B3", "invalid_arrivals"), (4, "0B1," * 16 + "0A6", "invalid_arrivals"),
        (5, "0enable,1revert", "invalid_controls"), (5, "0add,1add,2revert", "invalid_controls"),
        (5, "0add,1enable", "invalid_controls"), (5, "0add,13revert", "invalid_controls"),
        (5, "0add,0revert," * 4 + "1add,1revert", "invalid_controls"),
    ]:
        bad = args.copy()
        bad[pos] = value
        try:
            app.requirement(bad)
        except ValueError as error:
            assert str(error) == reason
        else:
            raise AssertionError(bad)


def check_roll(env):
    contract = json.loads(Path("product/os/os1.json").read_text(encoding="utf-8"))["roll"]
    f, limits = contract["fixture"], contract["limits"]
    args = f["args"]
    good = b"os1:00000003:COUNT_LT:7:ROLL:8"
    assert f["proposal"] == good.decode()
    assert limits["max_reuse_stride"] == 2 and limits["max_update_calls"] == 4

    def invoke(offer=None, *, pin=args, veto=None, reason=None):
        source = BytesIO(b"ignored" if offer is None else offer)
        flags = [] if offer is None else ["--proposal"]
        if veto is not None:
            flags += ["--veto", str(veto)]
        report = app.run(pin + flags, source, env)
        assert source.tell() == (0 if offer is None else min(len(offer), 34))
        assert report["reason"] == reason and report["status"] == ("refused" if reason else "accepted")
        assert report["matched"] == (None if offer is None else reason in (None, "rollback"))
        samples = list(map(int, pin[3].split(",")))
        starts = list(range(len(samples) - 7)) if pin[4] == "all" else list(map(int, pin[4].split(",")))
        expected = [sum(x < 7 for x in samples[i:i+8]) for i in starts]
        n = len(starts)
        assert report["intent"]["width"] == report["plan"]["width"] == 8
        assert list(report["intent"]["starts"]) == starts
        assert len(report["fixed"]) == limits["max_fixed_rows"] == 6
        assert [(r["block"], r["policy"]) for r in report["fixed"]] == [
            (b, p) for b in ("compact", "original") for p in ("direct", "rolling")
        ] + [("compact", "stride2"), ("original", "stride2")]
        for row in [report["selected"], *report["fixed"]]:
            trace, costs = row["trace"], row["costs"]
            assert [r["start"] for r in trace] == starts and row["counts"] == expected
            assert not row["active"] and not row["occupied"]
            assert row["retry"] == (None if veto is None else
                                   dict(tick=veto, start=starts[veto], block="original"))
            attempts = n + int(veto is not None)
            assert costs["checks"] == costs["lookup"] == row["attempts"] == attempts
            assert costs["commits"] == costs["dispatch"] == costs["yields"] == n
            assert costs["recovery"] == int(veto is not None)
            assert costs["lifecycle"] + costs["recovery"] == len(row["events"])
            assert costs["admission"] == 1 + int(row is report["selected"] and offer is not None)
            # Each try includes an eight-call original check. Retry adds a full pair recount.
            steps = attempts * 16 + 16 * int(veto is not None)
            loads = attempts * 8 + 8 * int(veto is not None)
            stores = probes = decisions = 0
            for i, r in enumerate(trace):
                assert r["veto"] == (i == veto)
                after = veto is not None and i > veto
                assert r["block"] == ("original" if after else row["block"])
                gap = starts[i] - starts[i-1] if i else None
                if after or row["policy"] == "direct":
                    assert r["mode"] == "direct"
                elif row["policy"] in ("rolling", "stride2"):
                    probes += 1
                    allowed = (1,) if row["policy"] == "rolling" else (1, 2)
                    assert r["mode"] == ("update" if gap in allowed else "seed")
                elif r["state"] == "active":
                    probes += 1
                    reset = any(at == i for at, _ in report["intent"]["controls"])
                    if gap in (1, 2) and not reset and trace[i-1]["mode"] != "direct":
                        assert r["mode"] == "update"
                    else:
                        decisions += 1
                        usable = i + 1 < n and starts[i+1] - starts[i] in (1, 2)
                        assert r["mode"] == ("seed" if usable else "direct")
                else:
                    assert r["mode"] == "direct"
                if r["mode"] == "update":
                    assert i and gap in (1, 2) and trace[i-1]["mode"] != "direct"
                calls = 2 * gap if r["mode"] == "update" else 8
                assert r["calls"] == calls
                loads += calls
                steps += calls * (2 if r["block"] == "original" else 1)
                stores += int(r["mode"] != "direct" and i != veto)
            assert costs["stores"] == stores and costs["block_steps"] == steps
            assert costs["probes"] == probes and costs["decisions"] == decisions
            assert costs["loads"] == costs["arithmetic"] == loads
            assert row["units"] == sum(costs.values())
        best = min(report["fixed"], key=lambda row: row["units"])
        assert report["best_fixed"] == best
        assert report["delta_units"] == report["selected"]["units"] - best["units"]
        return report

    base = invoke()
    assert base["plan"] == dict(f["plan"], policy="DIRECT")
    assert base["selected"] == base["fixed"][0] and base["selected"]["units"] == 306
    trial = invoke(good + b"\n")
    row = trial["selected"]
    assert trial["plan"] == f["plan"] and trial["fixed"] == base["fixed"]
    assert row["counts"] == f["counts"] == [4, 4, 3, 3, 2]
    assert [r["mode"] for r in row["trace"]] == ["seed", "update", "direct", "seed", "update"]
    assert row["events"] == [["add", 0], ["enable", 0], ["disable", 2], ["enable", 3], ["revert", 5]]
    assert row["activations"] == 2 and row["units"] == 286 and trial["delta_units"] == 42
    for reason, offer in f["refusals"].items():
        refused = invoke(offer.encode(), reason=reason)
        assert refused["plan"] == base["plan"] and refused["selected"]["events"] == []
        assert refused["selected"]["trace"] == base["selected"]["trace"]
    for bad in [b"", good + b"\x00", good + b"\n\n", good[:-1] + b"08", b"\xff"]:
        invoke(bad, reason="malformed_proposal")
    invoke(good * 2, reason="proposal_too_large")
    invoke(good.replace(b":7:", b":8:"), pin=args[:3] + ["1,2,3,4,5,6,8,9", "all", "-"],
           reason="wrong_threshold")
    assert f["veto"] == 4
    for veto in range(5):
        failed = invoke(good, veto=veto, reason="rollback")
        assert failed["plan"] == dict(base["plan"], block=dict(hex="930570003325b500", fuel=2))
        recovery = failed["selected"]
        assert recovery["events"][-2:] == [["rollback", veto], ["revert", veto]]
        if veto == f["veto"]:
            assert recovery["units"] == 352 and failed["delta_units"] == 42
            assert recovery["costs"]["stores"] == 3 and recovery["attempts"] == 6
    invoke(b"bad", veto=0, reason="malformed_proposal")
    assert invoke(good, pin=args[:-1] + ["0add,5revert"])["selected"]["activations"] == 0
    reset = invoke(good, pin=args[:-1] + ["0add,0enable,1disable,1enable,5revert"])
    assert reset["selected"]["trace"][1]["mode"] == "seed"
    cross = contract["crossover"]
    # Keep the previous miss and reseed controls with gaps just outside the new limit.
    for starts, n, modes, totals in [
        ("all", 5, ["seed"] + ["update"] * 4, [249, 306, 244]),
        ("0,3,6", 3, ["direct"] * 3, [194, 184, 190]),
        ("0,3,4", 3, ["direct", "seed", "update"], [177, 184, 172]),
        ("0,1,4,5", 4, ["seed", "update"] * 2, [223, 245, 217]),
        ("0,2,4", 3, ["seed", "update", "update"], [171, 184, 190]),
        ("0,2,3", 3, ["seed", "update", "update"], [165, 184, 172]),
        ("0,1,3,4", 4, ["seed"] + ["update"] * 3, [210, 245, 217]),
        ("0,2,5,7,10,13", 6, ["seed", "update"] * 2 + ["direct"] * 2, [361, 367, 379]),
    ]:
        samples = args[3] if starts in ("all", "0,2,4", "0,2,3", "0,1,3,4") else cross["samples"]
        test = invoke(good, pin=args[:3] + [samples, starts, f"0add,0enable,{n}revert"])
        assert [r["mode"] for r in test["selected"]["trace"]] == modes
        assert [r["units"] for r in [test["selected"], *test["fixed"][:2]]] == totals

    stride = contract["stride_two"]
    pin = stride["args"]
    offer = b"os1:00000004:COUNT_LT:7:ROLL:8"
    assert stride["proposal"] == offer.decode() and stride["veto"] == 2
    default = invoke(pin=pin)
    assert default["selected"] == default["fixed"][0]
    for bad, reason in [(good, "stale_generation"), (offer + b":2", "malformed_proposal")]:
        refused = invoke(bad, pin=pin, reason=reason)
        assert refused["selected"]["trace"] == default["selected"]["trace"]
    for veto in (None, 0, 1, 2):
        test = invoke(offer, pin=pin, veto=veto, reason=None if veto is None else "rollback")
        row = test["selected"]
        assert row["counts"] == stride["counts"] == [2, 0, 2]
        if veto is not None:
            assert test["plan"] == dict(default["plan"], block=dict(hex="930570003325b500", fuel=2))
            assert row["attempts"] == 4 and row["costs"]["commits"] == 3
            assert row["events"] == [["add", 0], ["enable", 0], ["rollback", veto], ["revert", veto]]
            assert row["costs"]["stores"] == veto
        else:
            assert test["plan"] == dict(f["plan"], generation="00000004")
        if veto in (None, 2):
            assert [r["mode"] for r in row["trace"]] == ["seed", "update", "update"]
            assert [r["calls"] for r in row["trace"]] == stride["calls"] == [8, 4, 4]
            totals = [row["units"]] + [r["units"] for r in test["fixed"]]
            assert totals == ([171, 184, 190, 208, 214, 166, 182] if veto is None else
                              [237, 251, 256, 275, 280, 232, 248])
            assert test["best_fixed"]["policy"] == "stride2" and test["delta_units"] == 5
    for controls in ("1disable,1enable", "1revert,1add,1enable"):
        reset = invoke(offer, pin=pin[:-1] + [f"0add,0enable,{controls},3revert"])
        assert [r["mode"] for r in reset["selected"]["trace"]] == ["seed", "seed", "update"]

    # A bad second arrival must fail the private update or the original retry independently.
    intent, _, _ = app.requirement(pin)
    blocks = app.checked_blocks(intent, None, env)
    for key in ("compact_bits", "pair_bits"):
        broken = dict(blocks)
        broken[key] = blocks[key][:-1] + [0]
        try:
            app.roll.replay(intent, broken, 2, "adaptive", offered=True)
        except ValueError as error:
            assert str(error) == "inconsistent_replay"
        else:
            raise AssertionError(key)

    # Same nine publications and input stream, with zero, one and two adjacent edges.
    assert len(cross["starts"]) == 3
    for reuse, starts in enumerate(cross["starts"]):
        generation = f"{5 + reuse:08x}"
        pin = ["roll", generation, "7", cross["samples"], starts, cross["controls"]]
        offer = f"os1:{generation}:COUNT_LT:7:ROLL:8".encode()
        test = invoke(offer, pin=pin)
        assert [r["units"] for r in test["fixed"][:2]] == [550, 568 - 18 * reuse]
        assert test["fixed"][4]["units"] == [472, 478, 472][reuse]
        assert test["selected"]["units"] == [477, 484, 478][reuse]
        # Widen stride two to three to reproduce the old adjacent-only crossover.
        wide = ",".join(str(i if i <= reuse else 3 * i) for i in range(9))
        test = invoke(offer, pin=pin[:3] + [cross["samples"] + ",0,1,2,3,4,5,6,7", wide, pin[5]])
        assert [r["units"] for r in test["fixed"][:2]] == [550, 568 - 18 * reuse]
        assert test["selected"]["units"] == [572, 555, 537][reuse]
        assert test["delta_units"] == [22, 5, 5][reuse]
    # One stride-two edge pays for exactly six probes and six stores.
    six = cross["stride_two"]
    assert len(six["starts"]) == 3
    for reuse, starts in enumerate(six["starts"]):
        test = invoke(good, pin=args[:3] + [cross["samples"], starts, six["controls"]])
        assert [r["units"] for r in test["fixed"][:2]] == [367, 379]
        assert test["fixed"][4]["units"] == 379 - 12 * reuse
        assert test["selected"]["units"] == [383, 372, 360][reuse]
        assert test["delta_units"] == [16, 5, 5][reuse]
    starts = ",".join(map(str, range(57)))
    assert len(starts) == limits["max_start_bytes"]
    full = invoke(good, pin=args[:3] + [",".join(["-2147483648", "2147483647"] * 32),
                                        starts, "0add,0enable,57revert"], veto=56, reason="rollback")
    assert full["selected"]["attempts"] == limits["max_attempts"] == 58
    assert full["fixed"][2]["costs"]["block_steps"] == limits["max_block_steps"] == 1856
    for pos, value, reason in [
        (2, "8", "unsupported_threshold"), (3, "1,2,3", "invalid_stream"),
        (4, "", "invalid_starts"), (4, "01", "invalid_starts"), (4, "5", "invalid_starts"),
        (4, "1,1", "invalid_starts"), (4, "2,1", "invalid_starts"), (4, starts + ",", "invalid_starts"),
        (5, "0enable,1revert", "invalid_controls"), (5, "0add,6revert", "invalid_controls"),
        (5, "0add,0enable", "invalid_controls"), (7, "5", "invalid_veto"),
    ]:
        bad = args + ["--veto", "0"]
        bad[pos] = value
        try:
            app.requirement(bad)
        except ValueError as error:
            assert str(error) == reason
        else:
            raise AssertionError(bad)


def check_fair_roll(env):
    contract = json.loads(Path("product/os/os1.json").read_text(encoding="utf-8"))["fair_roll"]
    f, limits = contract["fixture"], contract["limits"]
    args, good = f["args"], f["proposal"].encode()
    assert good == b"os1:00000008:COUNT_LT:7:ROLL:8"
    assert f["counts"] == dict(A=[2, 0, 2], B=[2, 1, 1])
    policies = ("direct", "rolling", "stride2")

    def audit(row, pin, veto):
        # Reconstruct release times, FIFO positions and wait independently of the ready counters.
        releases = {j: [at for at, job, n in pin["arrivals"] if job == j for _ in range(n)]
                    for j in "AB"}
        seen, last, saved = dict(A=[], B=[]), dict(A=0, B=0), {}
        turn, retry = "A", None
        tick = peak = steps = loads = stores = clears = probes = decisions = 0
        for grant in row["trace"]:
            job = grant["job"]
            peer = "B" if job == "A" else "A"
            depth = {j: sum(t <= tick for t in releases[j]) - len(seen[j]) for j in "AB"}
            assert depth[job] > 0 and (job == turn or not depth[turn])
            assert grant["first"] == len(seen[job]) and grant["peer"] == depth[peer]
            turn = peer
            active = grant["state"] == "active"
            cap = (4, 1, 2)[min(depth[peer], 2)] if active else (row["batch"] if not retry else 2)
            assert 0 < len(grant["items"]) <= grant["grant"] == cap
            assert grant["block"] == ("original" if retry else row["block"])
            decisions += int(active)
            for item in grant["items"]:
                i = len(seen[job])
                seq = pin["starts"][job]
                start = seq[i]
                assert releases[job][i] <= tick and item["start"] == start
                assert item["value"] == row["counts"][job][i]
                if (not retry and row["policies"][job] == "adaptive"
                        and any(at == tick for at, _ in pin["controls"])):
                    clears += len(saved)
                    saved.clear()
                assert item["previous"] == saved.get(job)
                policy = row["policies"][job]
                mode, calls = "direct", 8
                if not retry and (active or policy in ("rolling", "stride2")):
                    probes += 1
                    limit = 1 if policy == "rolling" else 2
                    if job in saved and start - saved[job] <= limit:
                        mode, calls = "update", 2 * (start - saved[job])
                    elif active:
                        decisions += 1
                        if i + 1 < len(seq) and seq[i + 1] - start <= 2:
                            mode = "seed"
                    else:
                        mode = "seed"
                assert (item["mode"], item["calls"]) == (mode, calls)
                steps += 16 + calls * (2 if grant["block"] == "original" else 1)
                loads += 8 + calls
                if veto == f"{job}:{i}":
                    assert not retry and grant["veto"] == i and item is grant["items"][-1]
                    retry = dict(job=job, index=i, tick=tick, start=start, block="original",
                                 previous=None, mode="direct", calls=8, value=item["value"])
                    steps += 32
                    loads += 16
                    clears += len(saved)
                    saved.clear()
                elif mode != "direct":
                    stores += 1
                    saved[job] = start
                elif job in saved:
                    clears += 1
                    del saved[job]
                seen[job].append(item["value"])
                tick += 1
                last[job] = tick
                if len(seen[peer]) < len(releases[peer]):
                    since = max(last[peer], releases[peer][len(seen[peer])])
                    peak = max(peak, tick - since)
        assert seen == row["counts"] and retry == row["retry"]
        assert row["max_wait"] == peak <= 2
        c = row["costs"]
        assert c["stores"] == stores and c["clears"] == clears + len(saved)
        assert c["probes"] == probes and c["decisions"] == decisions
        assert c["loads"] == c["arithmetic"] == loads and c["block_steps"] == steps
        assert c["dispatch"] == c["yields"] == len(row["trace"])

    def invoke(offer=None, *, pin=args, veto=None, reason=None):
        source = BytesIO(b"ignored" if offer is None else offer)
        flags = [] if offer is None else ["--proposal"]
        if veto:
            flags += ["--veto", veto]
        report = app.run(pin + flags, source, env)
        assert source.tell() == (0 if offer is None else min(len(offer), 34))
        assert report["reason"] == reason and report["status"] == ("refused" if reason else "accepted")
        assert report["matched"] == (None if offer is None else reason in (None, "rollback"))
        samples = list(map(int, pin[3].split(",")))
        counts = {}
        for job, csv in zip("AB", pin[4:6]):
            seq = list(range(len(samples) - 7)) if csv == "all" else list(map(int, csv.split(",")))
            assert list(report["intent"]["starts"][job]) == seq
            counts[job] = [sum(x < 7 for x in samples[i:i+8]) for i in seq]
        total = sum(map(len, counts.values()))
        rows = report["fixed"]
        assert len(rows) == limits["max_fixed_rows"] == 72
        assert [(r["block"], r["batch"], r["policies"]) for r in rows] == [
            (b, q, dict(A=a, B=p)) for b in ("compact", "original")
            for q in range(1, 5) for a in policies for p in policies]
        selected, best = report["selected"], report["best_fixed"]
        for row in [selected, best, *rows]:
            c = row["costs"]
            assert row["counts"] == counts and row["max_wait"] <= 2
            assert not row["active"] and not row["occupied"]
            assert c["polls"] == c["commits"] == total
            assert c["recovery"] == int(veto is not None)
            assert c["checks"] == row["attempts"] == total + c["recovery"]
            assert c["lookup"] == c["dispatch"] + c["recovery"]
            assert c["arrivals"] == len(report["intent"]["arrivals"])
            assert c["lifecycle"] + c["recovery"] == len(row["events"])
            assert c["admission"] == 1 + int(row is selected and offer is not None)
            assert row["units"] == sum(c.values())
            if veto:
                retry = row["retry"]
                assert f'{retry["job"]}:{retry["index"]}' == veto
                assert retry["block"] == "original" and retry["calls"] == 8
            if row is selected or row is best:
                audit(row, report["intent"], veto)
        assert {k: v for k, v in best.items() if k != "trace"} == min(rows, key=lambda r: r["units"])
        assert report["delta_units"] == selected["units"] - best["units"]
        return report

    base = invoke()
    assert base["plan"] == dict(f["plan"], policy="DIRECT", scheduler="FIXED", batch=2)
    assert base["selected"]["units"] == 369
    trial = invoke(good + b"\n")
    row = trial["selected"]
    assert trial["plan"] == f["plan"] and row["counts"] == f["counts"]
    assert trial["fixed"] == base["fixed"] and trial["best_fixed"]["units"] == 329
    assert row["events"] == [["add", 0], ["enable", 0], ["disable", 1], ["enable", 3], ["revert", 6]]
    assert row["units"] == 382 and row["activations"] == 2
    for reason, offer in f["refusals"].items():
        refused = invoke(offer.encode(), reason=reason)
        assert refused["plan"] == base["plan"] and refused["selected"]["events"] == []
        assert refused["selected"]["trace"] == base["selected"]["trace"]
    invoke(good * 2, reason="proposal_too_large")
    for job in "AB":
        for index in range(3):
            veto = f"{job}:{index}"
            failed = invoke(good, veto=veto, reason="rollback")
            assert failed["plan"] == dict(base["plan"], block=dict(hex="930570003325b500", fuel=2))
            if veto == f["veto"]:
                recovered = failed["selected"]
                assert recovered["retry"]["tick"] == f["retry_tick"] == 5
                assert recovered["trace"][-1]["items"][-1]["mode"] == "update"
                assert recovered["attempts"] == 7 and recovered["costs"]["stores"] == 2
                assert recovered["units"] == 448 and failed["delta_units"] == 35
    continuous = args[:-1] + ["0add,0enable,6revert"]
    both = invoke(good, pin=continuous)["selected"]
    assert both["units"] == 339 and both["costs"]["stores"] == 6
    assert [i["previous"] for g in both["trace"] for i in g["items"]] == [None, 0, None, 2, 0, 1]
    # Veto while both saved counts are live. B must lose its saved start too.
    lost = invoke(good, pin=continuous, veto="A:2", reason="rollback")["selected"]
    assert lost["retry"]["tick"] == 3 and lost["costs"]["clears"] == 2
    assert lost["trace"][-1]["block"] == "original"
    assert all(i["mode"] == "direct" and i["previous"] is None for i in lost["trace"][-1]["items"])
    declined = invoke(b"bad", veto="B:1", reason="malformed_proposal")
    assert declined["plan"]["block"]["fuel"] == 2 and not declined["selected"]["activations"]
    for actions in ("3disable,3enable", "3revert,3add,3enable"):
        reset = invoke(good, pin=args[:-1] + [f"0add,0enable,{actions},6revert"])["selected"]
        assert reset["costs"]["clears"] == 3
        assert [g["items"][0]["previous"] for g in reset["trace"]] == [None] * 4
    uneven = contract["uneven"]
    mixed = invoke(uneven["proposal"].encode(), pin=uneven["args"])
    assert mixed["selected"]["guard_stops"] == 1 and mixed["selected"]["units"] == 595
    assert mixed["best_fixed"]["policies"] == dict(A="direct", B="stride2")
    assert mixed["best_fixed"]["units"] == 569
    assert min(r["units"] for r in mixed["fixed"] if r["policies"]["A"] == r["policies"]["B"]) == 582

    # Only A's last window uses position 11. Both the discarded update and retry must agree.
    intent, _, _ = app.requirement(args)
    blocks = app.checked_blocks(intent, None, env)
    for key in ("compact_bits", "pair_bits"):
        broken = dict(blocks)
        broken[key] = blocks[key][:-1] + [0]
        try:
            app.fair_roll.replay(intent, broken, ("A", 2), dict(A="adaptive", B="adaptive"))
        except ValueError as error:
            assert str(error) == "inconsistent_replay"
        else:
            raise AssertionError(key)
    full = invoke(good, pin=args[:3] + [",".join(["-2147483648", "2147483647"] * 32),
                                        "all", "all", "0A57,0B57", "0add,0enable,114revert"],
                  veto="B:56", reason="rollback")
    assert full["selected"]["attempts"] == limits["max_attempts"] == 115
    assert full["selected"]["costs"]["commits"] == limits["max_publications"] == 114
    assert max(r["costs"]["block_steps"] for r in full["fixed"]) == limits["max_block_steps"] == 3680
    for pos, value, reason in [
        (2, "8", "unsupported_threshold"), (4, "1,1", "invalid_starts"), (5, "5", "invalid_starts"),
        (6, "0A2,0B4", "invalid_arrivals"), (6, "0A3,4B3", "invalid_arrivals"),
        (7, "0add,7revert", "invalid_controls"), (9, "A:3", "invalid_veto"),
        (9, "B:4", "invalid_veto"), (9, "2", "invalid_veto"),
    ]:
        bad = args + ["--veto", "A:0"]
        bad[pos] = value
        try:
            app.requirement(bad)
        except ValueError as error:
            assert str(error) == reason
        else:
            raise AssertionError(bad)


def check_session(env):
    contract = json.loads(Path("product/os/os1.json").read_text(encoding="utf-8"))["fair_roll"]
    f = contract["session"]
    limits, args, good = f["limits"], f["args"], f["proposal"].encode()
    assert args[3] == ",".join(["6", "7"] * 16)
    assert args[4:6] == ["0,3,6,9,12,15,18,21,24", "0,1,2,3,4,5,6,7,8"]
    assert f["veto"] == "A:8" and f["count_per_window"] == 4
    assert limits["max_preferences"] == 2 and limits["max_retained_windows"] == 0
    assert f["policies_in_tie_order"] == ["direct", "rolling", "stride2"]

    def invoke(offer=good, pin=args, veto=None, reason=None):
        flags = ["--proposal"] if offer is not None else []
        if veto:
            flags.extend(["--veto", veto])
        source, reviews = BytesIO(offer if offer is not None else b"ignored"), []
        result = app.run(pin + flags, source, env, preview=reviews.append)
        assert source.tell() == (0 if offer is None else min(34, len(offer)))
        assert result["status"] == ("refused" if reason else "accepted") and result["reason"] == reason
        review = result["review"]
        assert reviews == [review] and review["allowed_effects"] == []
        assert review["intent"] == dict(mask="if x < 7 then 1 else 0", sum_width=8)
        assert review["eligible"] == (offer is not None and reason in (None, "rollback"))
        if review["eligible"]:
            assert review["decoded"] == review["intent"]
        assert review["compact"] == dict(hex="13257500", fuel=1)
        assert review["original"] == dict(hex="930570003325b500", fuel=2)
        return result

    # Reconstruct each fixed prefix from the existing single-invocation service.
    # Charge a reset on every row, even with no live windows.
    def fixed_costs(swapped, veto=None):
        pins = args[:8]
        if swapped:
            pins[4:6] = pins[4:6][::-1]
        pin, _, _ = app.requirement(pins)
        rows = app.fair_roll.compare(pin, blocks, None, veto, False)["fixed"]
        return [r["units"] + 1 for r in rows]

    pin, _, _ = app.requirement(args)
    blocks = app.checked_blocks(pin, None, env)
    before, after, fault = fixed_costs(False), fixed_costs(True), fixed_costs(True, ("A", 8))
    cold = dict(A="stride2", B="stride2")
    first, second = dict(A="direct", B="rolling"), dict(A="rolling", B="direct")
    assert f["cold_policy"] == "stride2"
    clean = invoke()
    failed = invoke(veto=f["veto"], reason="rollback")
    assert clean["plan"]["policy"] == "ROLL" and failed["plan"]["policy"] == "DIRECT"
    assert failed["plan"]["block"] == failed["review"]["original"]
    for report, vetoed in ((clean, False), (failed, True)):
        s, fixed = report["selected"], report["fixed"]
        assert len(fixed) == limits["max_fixed_rows"] == 72
        assert s["publications"] == f["publications"] == 144 and s["attempts"] == 144 + vetoed
        assert s["costs"]["reset"] == len(s["invocations"]) == 8
        assert s["costs"]["preference_writes"] == 16 - 2 * vetoed
        assert s["costs"]["observations"] == 144 - 3 * vetoed
        assert s["units"] == sum(s["costs"].values())
        totals, selected = [0] * 72, 0
        for i, row in enumerate(s["invocations"]):
            recovered = vetoed and i == 7
            assert row["policies"] == (cold if i == 0 else first if i <= 4 else second)
            assert row["retained"] == (first if i < 4 else second)
            assert row["counts"] == dict(A=[4] * 9, B=[4] * 9)
            assert row["max_wait"] <= 2 and not row["occupied"]
            assert row["costs"]["checks"] == row["attempts"] == 18 + recovered
            assert row["costs"]["commits"] == 18 and row["costs"]["reset"] == 1
            assert row["units"] == sum(row["costs"].values())
            for j in "AB":
                items = [x for g in row["trace"] if g["job"] == j for x in g["items"]]
                assert items[0]["previous"] is None and items[0]["calls"] == 8
                assert [x["start"] for x in items] == list(range(0, 27, 3) if (j == "A") == (i < 4)
                                                           else range(9))
            selected += row["units"]
            assert s["prefix_units"][i] == selected == (f["veto_units"] if recovered else f["prefix_units"][i])
            costs = fault if recovered else before if i < 4 else after
            totals = [a + b for a, b in zip(totals, costs)]
            assert [r["prefix_units"][i] for r in fixed] == totals
            assert min(totals) == (f["veto_best_units"] if recovered else f["best_prefix_units"][i])
            assert report["prefix_best_indices"][i] == totals.index(min(totals))
            assert report["prefix_delta_units"][i] == selected - min(totals)
        assert report["best_fixed"] == fixed[totals.index(min(totals))]
        assert report["delta_units"] == selected - min(totals) == 347
        assert all(r["units"] == sum(r["costs"].values()) == r["prefix_units"][-1] for r in fixed)
    assert clean["selected"]["invocations"][:7] == failed["selected"]["invocations"][:7]
    last = failed["selected"]["invocations"][-1]
    assert last["retry"] == dict(job="A", index=8, tick=15, block="original", start=8,
                                 previous=None, mode="direct", calls=8, value=4)
    assert last["trace"][-2]["items"][-1]["mode"] == "update" and f["retry_tick"] == 15
    assert last["trace"][-1]["block"] == "original"

    # A veto immediately after the exchange would otherwise replace both choices.
    short = args[:-1] + ["1"]
    aborted = invoke(pin=short, veto="A:8", reason="rollback")["selected"]["invocations"]
    assert aborted[0]["retained"] == aborted[1]["policies"] == aborted[1]["retained"] == first
    assert aborted[1]["costs"]["preference_writes"] == aborted[1]["costs"]["scores"] == 0
    # An old A window at 2 would be eligible for an erroneous hit at 3.
    varied = args[:3] + ["-1,7,8,9,10,11,12,13,6,6,6,6,6,6,6", "0,1,2", "3,5,7",
                         "0A3,0B3", "0add,0enable,6revert", "--session", "1"]
    x, y = invoke(pin=varied)["selected"]["invocations"]
    assert x["counts"] == dict(A=[1, 1, 2], B=[3, 5, 7])
    assert y["counts"] == dict(A=[3, 5, 7], B=[1, 1, 2])
    assert y["policies"] == dict(A="rolling", B="stride2")
    assert y["trace"][0]["items"][0]["previous"] is None
    assert y["trace"][0]["items"][0]["mode"] == "seed"
    # One adjacent hit saves 18 units. Eight windows cost 17 to cache, nine cost 19.
    assert app.fair_roll.preference(8, 1, 0) == "rolling"
    assert app.fair_roll.preference(9, 1, 0) == "direct"
    assert app.fair_roll.preference(9, 1, 1) == "stride2"

    baseline = invoke(None)
    for offer, reason in [(b"bad", "malformed_proposal"), (good * 2, "proposal_too_large"),
                          (good.replace(b"0a", b"09"), "stale_generation"),
                          (good.replace(b":7:", b":8:"), "wrong_threshold"),
                          (good[:-1] + b"9", "over_budget")]:
        refused = invoke(offer, reason=reason)
        assert refused["plan"] == baseline["plan"] and refused["plan"]["policy"] == "DIRECT"
        assert refused["selected"]["units"] == baseline["selected"]["units"] + 8
        for row, base in zip(refused["selected"]["invocations"], baseline["selected"]["invocations"]):
            assert "retained" not in row and row["trace"] == base["trace"] and not row["events"]
        if reason == "wrong_threshold":
            assert refused["review"]["decoded"]["mask"] == "if x < 8 then 1 else 0"
    for bad in [args[:-1] + [s] for s in ("0", "5", "01", "x")] + [
            args[:7] + ["-"] + args[8:], contract["uneven"]["args"] + ["--session", "2"]]:
        try:
            app.requirement(bad)
        except ValueError as error:
            assert str(error) == "invalid_session"
        else:
            raise AssertionError(bad)

    # Isolate the selected service so a fixed original trial cannot catch this first.
    swapped, _, _ = app.requirement(args[:4] + args[4:6][::-1] + args[6:])
    broken = dict(blocks, pair_bits=blocks["pair_bits"].copy())
    broken["pair_bits"][15] = 1
    try:
        app.fair_roll.replay(swapped, broken, ("A", 8), second, offered=True, learn=True)
    except ValueError as error:
        assert str(error) == "inconsistent_replay"
    else:
        raise AssertionError("corrupt private retry")
    try:
        app.fair_roll.compare(pin, dict(blocks, compact=blocks["original"]),
                              app.roll.Extension(7, 8), None, True)
    except ValueError as error:
        assert str(error) == "inconsistent_reference"
    else:
        raise AssertionError("wrong compact artifact")
    full = invoke(pin=args[:3] + [",".join(["6", "7"] * 32), "all", "all", "0A57,0B57",
                                  "0add,0enable,114revert", "--session", "4"],
                  veto="B:56", reason="rollback")
    assert full["selected"]["publications"] == limits["max_publications"] == 912
    assert full["selected"]["attempts"] == limits["max_attempts"] == 913
    assert max(r["costs"]["block_steps"] for r in full["fixed"]) == limits["max_block_steps"] == 29216


def check_max8_trace(row, expected):
    trace = row["trace"]
    assert trace["method"] == "x86-64-inline-offsets-v1"
    if trace["status"] == "skipped":
        assert row["variant"] in ("gcc", "clang")
        assert trace["correct"] is None and trace["metrics"] == {} and trace["reason"]
        if row["status"] != "skipped":
            ops = row["instructions"]
            assert (not 1 < len(ops) <= 48 or row["metrics"]["code_bytes"] > 256
                    or ops[-1] != "ret" or not row["code_hex"].endswith("c3")
                    or any(not max8_trace.BODY.fullmatch(op) for op in ops[:-1]))
        return
    assert trace["status"] == "measured" and trace["correct"] is True
    assert trace["calls"] == len(expected)
    offsets = trace["offsets"]
    assert offsets == sorted(set(offsets)) and len(offsets) == len(row["instructions"])
    assert offsets[0] == 0 and offsets[-1] == row["metrics"]["code_bytes"] - 1
    assert trace["per_call"] == [len(offsets)] * len(expected)
    m = trace["metrics"]
    assert m["observed_instructions"] == sum(trace["per_call"]) == row["metrics"]["derived_instructions"]
    assert row["metrics"]["code_bytes"] < m["instrumented_code_bytes"] <= 1024
    assert m["trace_build_replay_wall_ns"] > 0
    if row["variant"] in ("gcc", "clang"):
        assert trace["join_values"] is None
        return
    if row["variant"] == "sse2":
        assert trace["log_bytes_per_call"] == 216
        assert len(trace["lane_values"]) == len(trace["join_values"]) == len(expected)
        xs = row["input"]["stream"]
        for i, start in enumerate(row["input"]["starts"]):
            w = xs[start:start+8]
            a = [sorted(w[k::4])[-1] for k in range(4)]
            b = [max(a[k], a[k ^ 1]) for k in range(4)]
            c = [max(b[k], b[k ^ 2]) for k in range(4)]
            assert trace["lane_values"][i] == [a, b, c]
            assert trace["join_values"][i] == [a[0], a[1], b[0], a[2], a[3], b[2], expected[i]]
        return
    assert m["instrumented_code_bytes"] == 339
    # Independent contiguous subranges in the actual order of completed joins.
    ranges = ([(0, end) for end in range(2, 9)] if row["variant"] == "reference" else
              [(0, 2), (2, 4), (0, 4), (4, 6), (6, 8), (4, 8), (0, 8)])
    xs = row["input"]["stream"]
    assert trace["join_values"] == [
        [sorted(xs[i+a:i+b])[-1] for a, b in ranges] for i in row["input"]["starts"]]


def check_max8_trace_refusals():
    limits = max8.CONTRACT["trace"]
    assert limits == dict(method="x86-64-inline-offsets-v1", max_original_bytes=256,
                          max_original_instructions=48, max_symbol_bytes=1024, record_bytes=8,
                          outside_proof=["instrumentation", "instruction counts", "native join values"])
    for op in ("jmp 0", "call rax", "ret", "mov eax,DWORD PTR [rip+0x4]", "mov r8d,eax",
               "mov DWORD PTR [rdi],eax", "movdqu xmm0,XMMWORD PTR [rdi+0x14]"):
        assert not max8_trace.supported([b"x", b"\xc3"], [op, "ret"], limits)
    assert max8_trace.supported([b"\x8b\x07", b"\xc3"], ["mov eax,DWORD PTR [rdi]", "ret"], limits)
    for n, size in [(49, 2), (48, 6)]:
        assert not max8_trace.supported([b"x" * size] * (n-1) + [b"\xc3"],
                                        ["mov eax,ecx"] * (n-1) + ["ret"], limits)
    with patch.object(max8_native.shutil, "which", return_value=None):
        missing = max8_native.native("gcc", None, [], [], True, limits)
        check_max8_trace(dict(missing, variant="gcc"), [])

    def refuse(action, message):
        try:
            action()
        except ValueError as exc:
            assert str(exc) == message
        else:
            raise AssertionError("bad trace accepted")

    steps = [("ret", b"\xc3")]
    refuse(lambda: max8_trace.check_copy(steps, [], []), "incomplete instrumented copy")
    refuse(lambda: max8_trace.check_copy(steps, [b"x"], ["ret"]), "instrumented copy mismatch")
    original = max8_trace.plan

    def replay():
        return max8_native.native("balanced", max8.TREES["balanced"],
                                  [[-1, -4, 0, 1, 2, 3, 4, 5]], [5], True, limits)

    # These changes leave the final answer intact. Exercise the actual logging
    # path with an absent return marker, a repeated offset and a stale join.
    for old, new, message in [
            ("mov DWORD PTR [r8],0x3a", None, "trace path or return mismatch"),
            ("mov DWORD PTR [r8],0x2", "mov DWORD PTR [r8],0x0", "trace path or return mismatch"),
            ("mov DWORD PTR [r8+0x4],eax", "mov DWORD PTR [r8+0x4],ecx", "trace join mismatch")]:
        def changed(*args):
            plan = original(*args)
            index = plan.index((old, None))
            plan[index:index+1] = [(new, None)] if new else []
            return plan

        with patch.object(max8_trace, "plan", changed):
            refuse(replay, message)

    # A complete sequence of offsets still requires a correct signed return.
    def wrong_return(_, log):
        log[0], log[2] = 0, 2
        return 0

    refuse(lambda: max8_trace.replay(wrong_return, [b"ab", b"\xc3"], ["mov eax,ecx", "ret"],
                                     None, [[-1] * 8], [-1], limits),
           "trace path or return mismatch")

    # The wrong middle shuffle preserves the low-lane answer for this window.
    # All four intermediate lanes still have to agree with the index sets.
    vector = max8.CONTRACT["sse2"]["tree"]
    source, ops, depth = max8_native.sse2_assembly()
    mutated = (source.replace("0xb1", "0xe4"),
               [op.replace("0xb1", "0xe4") for op in ops], depth)
    with patch.object(max8_native, "sse2_assembly", return_value=mutated):
        refuse(lambda: max8_native.native("sse2", vector, [[6, 7, 8, 0, -1, 5, 2, 3]],
                                          [8], True, limits), "trace lane mismatch")
    refuse(lambda: max8.check_replay(dict(max8.TREES, sse2=max8.TREES["balanced"],
                                          results=[[8, 8, 8]], vm_bits=30), [8], True),
           "unexpected VM replay")


def check_max8_bench(rows):
    names = [r["variant"] for r in rows if r["status"] != "skipped"]
    profiles = ["stride1", "stride8", "block1", "block8", "block64", "block512"]
    stream = [37 * i % 257 - 128 for i in range(8200)]
    stream[:24] = [-2147483648] * 8 + [-7, -6, -5, -4, -3, -2, -1, -1] + [2147483647, -2147483648] * 4
    costs = {}
    for row in rows:
        b = row["bench"]
        assert b["method"] == "max8-native-panel-v1"
        if row["status"] == "skipped":
            assert b["status"] == "skipped" and b["correct"] is None and b["metrics"] == {}
            continue
        assert b["status"] == "measured" and b["correct"] is True
        assert b["variants"] == names and b["profile_order"] == profiles
        assert b["caller_compiler"] == rows[0]["compiler"] and b["caller_version"] == rows[0]["version"]
        assert b["caller_flags"] == rows[0]["flags"] and b["clock"] == "perf_counter_ns"
        assert b["calls_per_round"] == 6 * b["calls_per_sample"] == 6150 * 4096
        assert b["stream"] == stream and set(b["profiles"]) == set(profiles)
        cfg = b["parameters"]
        assert cfg == max8.CONTRACT["bench"] and cfg["warmup_rounds"] == 1
        assert cfg["max_output_bytes"] == b["calls_per_sample"] * 4
        assert cfg["passes_per_sample"] == 4096 and cfg["sample_rounds"] == 9
        m = b["metrics"]
        costs[row["variant"]] = m
        for p, block in zip(profiles, [None, None, 1, 8, 64, 512]):
            profile = b["profiles"][p]
            starts = profile["starts"]
            steps = ([int(p[-1])] * 1024 if block is None
                     else ([1] * block + [8] * block) * (512 // block))
            assert starts[0] == 0 and [y-x for x, y in zip(starts, starts[1:])] == steps
            assert profile["results"] == [max(stream[i:i+8]) for i in starts]
            times = m["samples_wall_ns"][p]
            assert len(times) == 9 and all(type(t) is int and t > 0 for t in times)
        rounds = [sum(m["samples_wall_ns"][p][i] for p in profiles) for i in range(9)]
        assert m["round_wall_ns"] == rounds and m["median_execution_wall_ns"] == sorted(rounds)[4]
        assert 0 < m["shared_caller_build_load_wall_ns"] < m["shared_setup_wall_ns"]
        assert 0 < row["metrics"]["compile_link_wall_ns"] < row["metrics"]["native_setup_wall_ns"]
        lean = row["shared_lean_build_replay_wall_ns"] if "tree" in row else 0
        assert m["setup_wall_ns"] == (m["shared_setup_wall_ns"] + m["preflight_wall_ns"]
                                     + row["metrics"]["native_setup_wall_ns"] + lean)
        assert m["total_wall_ns"] == m["setup_wall_ns"] + sorted(rounds)[4]
        assert m["experiment_wall_ns"] > m["setup_wall_ns"] + sum(rounds)
    assert len({m["experiment_wall_ns"] for m in costs.values()}) == 1
    compilers = [v for v in names if v in ("gcc", "clang")]
    pools = [("compiler", compilers), ("fixed", ["reference", *compilers])]
    if "sse2" in names:
        pools.append(("existing", names[:-1]))
    for pool, options in pools:
        fastest = min(options, key=lambda v: costs[v]["median_execution_wall_ns"])
        cheapest = min(options, key=lambda v: costs[v]["total_wall_ns"])
        for m in costs.values():
            c = m["comparisons"][pool]
            assert c["fastest"] == fastest and c["cheapest_total"] == cheapest
            assert c["total_delta_wall_ns"] == m["total_wall_ns"] - costs[cheapest]["total_wall_ns"]
            saving = costs[fastest]["median_execution_wall_ns"] - m["median_execution_wall_ns"]
            assert c["execution_saving_wall_ns"] == saving
            for prefix, setup in [("", "setup_wall_ns"), ("experiment_", "experiment_wall_ns")]:
                n = c[prefix + "break_even_panels"]
                if saving <= 0:
                    assert n is None
                else:
                    need = max(0, m[setup] - costs[fastest]["setup_wall_ns"]) * 4096
                    assert (n-1) * saving < need <= n * saving


def check_max8_bench_controls():
    for flags in [[], ["--compare", "--stdin"], ["--compare", "--trace"]]:
        proc = subprocess.run([sys.executable, "-B", "product/max8.py", "--bench", *flags],
                              input=b"", capture_output=True, timeout=10)
        assert proc.returncode == 2 and not proc.stdout and b"--bench requires" in proc.stderr

    # Compiler A has cheaper setup, B runs faster, reference beats both.
    for execution, panels in [(4, 7), (7, None), (8, None)]:
        costs = {v: dict(setup_wall_ns=start, median_execution_wall_ns=t)
                 for v, start, t in [("gcc", 1, 10), ("clang", 6, 7),
                                     ("reference", 20, 5), ("balanced", 11, execution)]}
        max8_bench.compare(costs, 4, 100)
        comparison = costs["balanced"]["comparisons"]
        c = comparison["compiler"]
        assert c["cheapest_total"] == "gcc" and c["fastest"] == "clang"
        assert c["break_even_panels"] == panels
        assert c["experiment_break_even_panels"] == (126 if execution == 4 else None)
        assert comparison["fixed"]["fastest"] == "reference"
        assert comparison["fixed"]["break_even_panels"] == (0 if execution == 4 else None)

    # A correct final pass cannot hide an earlier omission or swapped pair.
    def corrupt(_, stream, starts, count, passes, out):
        out[2], out[3] = -1, 0
        if swap:
            out[0], out[1] = 0, -1

    expected = b"\xff" * 4 + b"\0" * 4
    for swap, size in [(True, 16), (False, 16), (False, 15)]:
        try:
            max8_bench.sample(corrupt, None, None, [0, 1], expected, bytearray((expected * 2)[:size]), 2)
        except ValueError as exc:
            assert str(exc) == ("native batch mismatch" if size == 16 else "invalid native batch size")
        else:
            raise AssertionError("incorrect native batch accepted")


def check_max8():
    stream = [6, 7, 8, 0, -1, 5, 2, 3, 4, 1, 0, 9, 8, 7, 6, 5, 4, 3, 2, 1]
    fixture = dict(stream=stream, starts=[0, 1, 3, 11, 12])
    lo, hi = -(2**31), 2**31 - 1
    assert max8.LIMITS == dict(input_bytes=131072, stream_length=8200, starts_length=1025,
                               width=8, min_value=lo, max_value=hi, vm_stack_per_node=3,
                               vm_fuel_per_node=6, vm_bits_per_node=30)

    def invoke(data=None, invalid=False, trace=False, bench=False, sse2=False):
        args = [sys.executable, "-B", "product/max8.py", "--compare"]
        if sse2:
            args.append("--sse2")
        if bench:
            args.append("--bench")
        if trace:
            args.append("--trace")
        if data is not None:
            args.append("--stdin")
            if type(data) is not bytes:
                data = json.dumps(data).encode()
        proc = subprocess.run(args, input=data, capture_output=True, timeout=120)
        if invalid:
            assert proc.returncode == 1 and proc.stdout == b"" and b"invalid max8" in proc.stderr
            return
        assert proc.returncode == 0, proc.stderr
        rows = [json.loads(line) for line in proc.stdout.splitlines()]
        variants = ["reference", "balanced", "gcc", "clang"]
        assert [r["variant"] for r in rows] == variants + (["sse2"] if sse2 else [])
        assert len({r["shared_lean_build_replay_wall_ns"] for r in rows}) == 1
        assert rows[0]["code_hex"] != rows[1]["code_hex"]
        for r in rows:
            assert r["schema"] == "sloprove-bench-v1" and r["workload"] == "max8-v1"
            assert r["target"] == "x86-64-linux-sysv"
            assert r["input"] == (fixture if data is None else json.loads(data))
            assert ("trace" in r) == trace
            assert ("bench" in r) == bench
            if r["variant"] in ("gcc", "clang") and not shutil.which(r["variant"]):
                assert r["status"] == "skipped" and r["correct"] is None and r["metrics"] == {}
                if trace:
                    check_max8_trace(r, [])
                continue
            assert r["status"] == "fixture" and r["correct"] is True
            xs = r["input"]["stream"]
            expected = [sorted(xs[i:i+8])[-1] for i in r["input"]["starts"]]
            assert r["results"] == expected
            if trace:
                check_max8_trace(r, expected)
            if data is None:
                assert expected == [8, 8, 5, 9, 8]
            m = r["metrics"]
            assert m["compile_link_wall_ns"] > 0
            assert m["code_bytes"] == len(bytes.fromhex(r["code_hex"])) > 0
            if r["variant"] in ("reference", "balanced"):
                assert m["code_bytes"] == 59 and m["comparisons"] == 7
                assert m["derived_instructions"] == 23 * len(expected)
                assert m["comparison_depth"] == (7 if r["variant"] == "reference" else 3)
                assert r["vm_bits_per_node"] == 30
                assert sum(s.startswith("cmovl ") for s in r["instructions"]) == 7
            if r["variant"] == "sse2":
                assert r["tree"] == [[[0, 4], [1, 5]], [[2, 6], [3, 7]]]
                assert r["verification"]["theorem"] == "Max8.sse2_exact"
                assert r["vm_bits_per_node"] == 30
                assert m["code_bytes"] == 84 and m["derived_instructions"] == 21 * len(expected)
                assert m["comparisons"] == 7 and m["comparison_depth"] == 3
                assert m["lane_comparisons"] == 12 and m["vector_comparisons"] == 3
                assert r["instructions"].count("pcmpgtd xmm2,xmm1") == 3
                assert sum(s.startswith("movdqu ") for s in r["instructions"]) == 2
        if bench:
            check_max8_bench(rows)

    invoke()
    invoke(trace=True)
    check_max8_bench_controls()
    invoke(bench=True)
    invoke(trace=True, sse2=True)
    invoke(bench=True, sse2=True)
    invoke(dict(fixture, starts=[0, 13]), invalid=True, trace=True)
    for bad in ([0, 13], [12, -1]):
        invoke(dict(fixture, starts=bad), invalid=True, trace=True, sse2=True)
    bad_flags = subprocess.run([sys.executable, "-B", "product/max8.py", "--trace"],
                               capture_output=True, timeout=10)
    assert bad_flags.returncode == 2 and bad_flags.stdout == b"" and b"requires --compare" in bad_flags.stderr
    check_max8_trace_refusals()
    # All 256 assignments of signed endpoints, then negatives and a unique
    # interior winner in each position. Exercise both caps, order and repetition.
    xs = [hi if mask & (1 << i) else lo for mask in range(256) for i in range(8)]
    xs += [-7, -6, -5, -4, -3, -2, -1, -1]
    xs += [1 if i == pos else -2 for pos in range(8) for i in range(8)]
    xs += [i - 4000 for i in range(8200 - len(xs))]
    starts = list(range(8192, -1, -8))
    starts[2] = 8192  # Repeat in the filler region, preserving every endpoint mask.
    invoke(dict(stream=xs, starts=starts))
    invoke(dict(stream=xs, starts=starts), trace=True)
    # All eight single winners among minima, every cross-half tie, signed
    # negatives and both equal endpoints are included in the same capped run.
    invoke(dict(stream=xs, starts=starts), trace=True, sse2=True)

    for bad in ([-1], [0, 13], [], [False], [1.0], ["1"], [0] * 1026):
        invoke(dict(fixture, starts=bad), invalid=True)
    for bad in ([0] * 7, [0] * 8201, stream + [lo - 1], stream + [hi + 1],
                stream + [True], stream + [1.0]):
        invoke(dict(stream=bad, starts=[0]), invalid=True)
    for bad in (b'{', b'{"starts":[],"starts":[0],"stream":[1,2,3,4,5,6,7,8]}',
                dict(fixture, width=7), json.dumps(fixture).encode().ljust(131073)):
        invoke(bad, invalid=True)

    # Equality on the public outputs alone would miss a substituted tree.
    for changed in (dict(balanced=max8.TREES["reference"]), dict(results=[[True, 1]])):
        replay = dict(max8.TREES, results=[[1, 1]], vm_bits=30)
        replay.update(changed)
        try:
            max8.check_replay(replay, [1])
        except ValueError:
            pass
        else:
            raise AssertionError("unexpected VM replay accepted")

    # The linked listing still matches this mutated emitter. Signed replay must fail.
    tree = max8.TREES["balanced"]
    source, ops, depth = max8_native.assembly(tree)
    unsigned = (source.replace("cmovl ", "cmovb "),
                [op.replace("cmovl ", "cmovb ") for op in ops], depth)
    with patch.object(max8_native, "assembly", return_value=unsigned):
        try:
            max8_native.native("balanced", tree, [[lo, hi] * 4], [hi], False)
        except ValueError as exc:
            assert str(exc) == "native replay mismatch"
        else:
            raise AssertionError("unsigned maximum accepted")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("smoke checks require Python assertions")
    check_wasm()
    check_max8()
    print("PASS Sloprove L0 — max8 VM, native trees, fixed baselines and refusals checked")
    with imports(MODULES + plan.RV64) as env, tempfile.TemporaryDirectory(
            dir="product", prefix="smoke-") as tmp:
        check(env, Path(tmp))
        check_rv64(env)
        check_predicate(env)
        check_predicate_roll(env)
        check_app(env)
        check_fair(env)
        check_roll(env)
        check_fair_roll(env)
        check_session(env)
    print("PASS Sloprove Optimizer — 38 -> 36 bytes, result 8192, limits and refusals checked")
    print("PASS Sloprove OS — RV64 threshold, exact proposals, fallback and rollback checked")
    print("PASS Sloprove OS — compact AxiomLang predicate, typed review, binding, retry and terminal refusal checked")
    print("PASS Sloprove OS — compact predicate to ROLL 8, exact counts, retry and committed prefixes checked")
    print("PASS Sloprove OS — COUNT_LT creation, cooperative service, fixed baselines and recovery checked")
    print("PASS Sloprove OS — FAIR 2 staging, two FIFO queues, fixed grants and private retry checked")
    print("PASS Sloprove OS — ROLL 8 creation, stride two, gaps, fixed crossover and private retry checked")
    print("PASS Sloprove OS — FAIR 2 over ROLL 8, private caches, fixed pairs and rollback checked")
    print("PASS Sloprove OS — changing FAIR 2 work, per-job preferences, prefixes and recovery checked")
