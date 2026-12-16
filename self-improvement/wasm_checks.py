"""Offline checks. Only hash-pinned, supervisor-supplied modules may run."""
from base64 import b64encode
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
from time import perf_counter_ns
from unittest.mock import mock_open, patch

import wasm_opt as opt


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def active(offset, payload):
    # Positive signed LEBs for the small synthetic cases.
    return b"\x00\x41" + offset + b"\x0b" + opt.vector(payload)


MEMORY = b"\x05\x03\x01\x00\x01"
META = b"\0" + opt.vector(opt.vector(b"target_features") + b"\0")


def module(*rows, memory=MEMORY):
    return (opt.HEADER + memory + b"\x0b" +
            opt.vector(opt.uleb(len(rows)) + b"".join(rows)) + META)


def unchanged(blob, **options):
    result = opt.optimize(blob, **options)
    output, info = result
    check(output == blob and not info["changed"] and "fallback" in info["checks"]
          and info["input_sha256"] == info["output_sha256"] == sha256(blob).hexdigest()
          and info["input_bytes"] == info["output_bytes"] == len(blob)
          and result == opt.optimize(blob, **options), "unstable or missing fallback")


def controls():
    first = active(b"\x01", b"A")
    last = active(b"\x02", bytes(128))
    blob = module(first, last)
    plan = opt.propose(blob, fresh_zero=True)
    check(plan == opt.Plan(sha256(blob).hexdigest(), 1, 2, 128), "wrong plan")
    output, info = opt.optimize(blob, plan=plan, fresh_zero=True)
    check(output == module(first) and info["changed"] and all(info["checks"].values())
          and info["schema"] == "sloprove-wasm-v1" and info["pass"] == opt.PASS
          and info["assumptions"] == {"fresh_zero": True}, "length boundary or metadata")
    check(opt.optimize(blob, fresh_zero=True) == (output, info), "plan replay")
    check(opt.propose(blob) is None, "assumed fresh memory")
    unchanged(blob)
    unchanged(blob, fresh_zero=1)
    unchanged(blob, plan=plan)
    unchanged(module(active(b"\x01", b"B"), last), plan=plan, fresh_zero=True)
    for bad in (replace(plan, length=127), replace(plan, offset=1),
                replace(plan, segment_index=0), replace(plan, segment_index=True), {}):
        unchanged(blob, plan=bad, fresh_zero=True)

    boundary = active(b"\xff\xff\x03", b"\0")
    check(opt.optimize(module(boundary), fresh_zero=True)[0] == module(),
          "last memory byte")
    explicit = b"\2\0" + last[1:]
    check(opt.optimize(module(explicit), fresh_zero=True)[0] == module(),
          "explicit memory zero")
    imported = b"\x02" + opt.vector(b"\x01\x03env\x06memory\x02\x01\x01\x01")
    hosted = module(last, memory=imported)
    unchanged(hosted)
    elided = opt.optimize(hosted, fresh_zero=True)[0]
    check(elided == module(memory=imported), "imported memory")

    def dirty_host(data):
        image = bytearray(opt.PAGE)
        image[2] = 165
        for offset, payload, _ in opt.segments(opt.sections(data)[11][1], opt.PAGE):
            image[offset:offset + len(payload)] = payload
        return image[2]

    check((dirty_host(hosted), dirty_host(elided)) == (0, 165), "dirty host control")
    # Valid code explicitly drops segment 0. Omitting the data count instead
    # must also fail, even though the active data would otherwise qualify.
    before = bytes.fromhex("01 04 01 60 00 00 03 02 01 00") + MEMORY
    drop = bytes.fromhex("0a 07 01 05 00 fc 09 00 0b")
    indexed = module(last, memory=before + b"\x0c\x01\x01" + drop)
    opt.validate(indexed)
    unchanged(indexed, fresh_zero=True)
    unchanged(module(last, memory=before + drop), fresh_zero=True)
    for refused in (
        module(), output, module(last, first), module(last, last),
        module(active(b"\x01", b"AB"), last),
        module(active(b"\x02", b"")), module(active(b"\x02", b"\x00\x01")),
        module(active(b"\x7f", b"\0")), module(active(b"\x80\x80\x04", b"\0")),
        module(active(b"\xff\xff\x03", b"ab"), last),
        module(b"\x01\x01\0"), module(b"\0\x23\0\x0b\1\0"),
        module(b"\x02\x01" + last[1:]), module(last, memory=b""),
        module(last, memory=MEMORY + b"\x0c\x01\x01"),
        module(last, memory=b"\x05\x04\x01\x03\x01\x01"),
        module(last, memory=b"\x05\x03\x01\x04\x01"),
        module(last, memory=b"\x05\x05\x02\0\1\0\1"),
        module(last, memory=b"\x05\x03\x01\0\x11"),
        module(last, memory=b"\x01\x01\xff" + MEMORY),  # validator must reject
        module(*([first] * 256 + [last])), blob + b"\0\x05\x04name",
        blob[:-1], blob + b"\x0b\x01\0", b"", opt.HEADER + b"\x0b\x80",
        opt.HEADER + b"\x0b\xff\xff\xff\xff\x10",
        opt.HEADER + b"\x0b" + b"\x80"*5 + b"\0", bytes(opt.MAX_BYTES + 1),
    ):
        unchanged(refused, fresh_zero=True)
    with patch.object(opt.subprocess, "run", side_effect=FileNotFoundError):
        unchanged(blob, fresh_zero=True)
    with patch.object(opt, "validate", side_effect=[None, opt.Refusal("output invalid")]):
        check(opt.optimize(blob, fresh_zero=True)[0] == blob, "failed output published")
    print("Wasm plan, bounds, metadata and fallback controls passed")


def function(ops):
    # () -> i32, no locals.
    prefix = opt.HEADER + bytes.fromhex("01 05 01 60 00 01 7f 03 02 01 00")
    return prefix + b"\x0a" + opt.vector(b"\1" + opt.vector(b"\0" + ops + b"\x0b")) + META


def comparisons():
    # A comparison opcode can also be the final byte of an immediate.
    fake = b"\x41\x48\x45"
    opt.validate(function(fake))
    i32s = b"\x41\x7f\x41\x01"
    old = new = b""
    for opcode, inverse in ((0x46, 0x47), (0x48, 0x4E), (0x49, 0x4F),
                            (0x4A, 0x4C), (0x4B, 0x4D)):
        for a, b in ((opcode, inverse), (inverse, opcode)):
            old += i32s + bytes([a, 0x45, 0x1A])
            new += i32s + bytes([b, 0x1A])
    # Make the function length cross the 128 byte encoding boundary.
    prefix = b"\x01" * 53
    source = function(prefix + old + fake)
    expected = function(prefix + new + fake)
    folded, info = opt.fold_comparisons(source)
    check(folded == expected and info["plan"] == {"eqz_removed": 10}
          and len(source) - len(folded) == 12, "comparison mapping or length fields")
    check(opt.fold_comparisons(function(i32s + b"\x48\x45\x45"))[0]
          == function(i32s + b"\x48"), "double negation")
    for blob in (expected, function(fake), function(b"\x48\x45"),
                 function(b"\x41\x80"), function(i32s + b"\x48\x45\xfc\0"),
                 source + b"\0\x05\x04name", function(b"\1" * 65536 + fake)):
        result = opt.fold_comparisons(blob)
        check(result[0] == blob and result == opt.fold_comparisons(blob)
              and "fallback" in result[1]["checks"], "unsafe code edit")
    with patch.dict(opt.INVERSE, {0x48: 0x4F}):
        output, info = opt.fold_comparisons(source)
        check(output == source and info["checks"]["fallback"] == "comparison mismatch",
              "unsigned substitution escaped check")
    print("Wasm comparison and instruction boundary checks passed")


def refused_pair(src, dst, *, fresh_zero=False):
    # Both binaries must pass validation. Require an explicit refusal from Lean.
    opt.validate(src)
    opt.validate(dst)
    lean_refused(src, dst, fresh_zero=fresh_zero)


def lean_refused(src, dst, *, fresh_zero=False):
    try:
        opt.require_witness(src, dst, fresh_zero=fresh_zero)
    except opt.Refusal as err:
        check(str(err) == "Lean witness refused", "expected a checked refusal")
    else:
        raise RuntimeError("incorrect pair accepted")


def dispatch_controls():
    args = bytes.fromhex("41 7f 41 02")
    before = args + b"\x49\x45"
    after = args + b"\x4f"
    # A nested if has its own else. The immediate 0b must stay inside the arm.
    arms = bytes.fromhex("04 40 41 0b 04 40 01 05 01 0b 05 41 05 1a 0b 41 01")
    src, dst = function(before + arms), function(after + arms)
    output, report = opt.fold_comparisons(src)
    check(output == dst and "identical dispatch" in report["proof_scope"]
          and report["checks"]["lean_witness"], "nested if dispatch")
    refused_pair(src, function(after + arms.replace(b"\x41\x05", b"\x41\x06")))

    # Valid Wasm, outside the restricted dispatch theorem. A second fold in
    # the outer arm would make its instructions differ across the two sides.
    for tail in (bytes.fromhex("04 7f 41 01 05 41 02 0b"),
                 b"\x04\x40" + before + b"\x1a\x0b\x41\x01"):
        blob = function(before + tail)
        opt.validate(blob)
        result = opt.fold_comparisons(blob)
        check(result[0] == blob and result[1]["checks"] == {"fallback": "Lean witness refused"}
              and result == opt.fold_comparisons(blob), "unsupported if adopted")

    # Check the Lean decoder directly as well as the public fallback. Both
    # sides carry the same malformed control bytes and correct frame lengths.
    for tail in ("04 40 01", "04 40 05 05 0b 41 01", "04 40 02 40 05 0b 0b 41 01"):
        suffix = bytes.fromhex(tail)
        blob = function(before + suffix)
        lean_refused(blob, function(after + suffix))
        result = opt.fold_comparisons(blob)
        check(result[0] == blob and result[1]["checks"] == {"fallback": "validation failed"}
              and result == opt.fold_comparisons(blob), "malformed control adopted")
    print("Wasm nested dispatch, arm and malformed control checks passed")


def header_controls():
    # (i32) -> i32, one additional i32 local. Both indices are valid.
    prefix = opt.HEADER + bytes.fromhex("01 06 01 60 01 7f 01 7f 03 02 01 00")

    def wrap(body):
        return prefix + b"\x0a" + opt.vector(b"\1" + opt.vector(body)) + META

    start = bytes.fromhex("01 01 7f 03 40 20 00 41 02")
    end = bytes.fromhex("04 40 01 0b 0b 41 01 0b")
    source = wrap(start + b"\x49\x45" + end)
    target = start + b"\x4f" + end
    output, info = opt.fold_comparisons(source)
    check(output == wrap(target) and info["checks"]["lean_witness"]
          and "local.get 0" in info["proof_scope"], "loop predicate lost")

    # Inject well-typed changes after the proposal's signature check.
    for index, value in ((6, 1), (8, 3)):
        changed = target[:index] + bytes([value]) + target[index + 1:]
        opt.validate(wrap(changed))
        with patch.object(opt, "fold_body", return_value=(changed, 1)):
            result = opt.fold_comparisons(source)
            check(result[0] == source and result == opt.fold_comparisons(source)
                  and result[1]["checks"] == {"fallback": "Lean witness refused"},
                  "changed predicate operand adopted")

    # Remove the parameter and local group. The original local.get is now invalid.
    missing = function(start[3:] + b"\x49\x45" + end[:-1])
    result = opt.fold_comparisons(missing)
    check(result[0] == missing and result == opt.fold_comparisons(missing)
          and result[1]["checks"] == {"fallback": "validation failed"},
          "missing local accepted")
    print("Wasm loop predicate loads and unchanged fallback controls passed")


def witnesses():
    args = b"\x41\x7f\x41\x01"
    src = function(args + b"\x49\x45")
    dst = function(args + b"\x4f")
    # Inject a well-typed signed substitution after the Python fold checks.
    with patch.object(opt, "fold_body", return_value=(b"\0" + args + b"\x4e\x0b", 1)):
        out, info = opt.fold_comparisons(src)
        check(out == src and info["checks"] == {"fallback": "Lean witness refused"},
              "wrong signedness escaped adoption check")
    refused_pair(src, dst[:-1] + b"\x01")  # custom section changed
    refused_pair(function(b"\x41\x49\x45"), function(b"\x41\x4f"))
    # Valid padded code length still saves a byte, but is not the exact rebuild.
    twice = function(args + b"\x49\x45\x45")
    once = function(args + b"\x49")
    start = opt.sections(once)[10][0] + 1
    padded = once[:start] + bytes([once[start] | 128, 0]) + once[start + 1:]
    refused_pair(twice, padded)
    last = active(b"\x02", b"\0")
    prior = active(b"\x02", b"A")
    refused_pair(module(prior, last), module(prior), fresh_zero=True)
    refused_pair(module(prior), module(), fresh_zero=True)
    refused_pair(module(active(b"\x80\x80\x04", b"\0")), module(), fresh_zero=True)
    refused_pair(module(last), module())
    # A valid candidate exceeding the checker budget must not be published.
    oversized = function(b"\x01" * opt.CHECK_BYTES + args + b"\x49\x45")
    out, info = opt.fold_comparisons(oversized)
    check(out == oversized and info["checks"] == {"fallback": "Lean witness size limit"},
          "uncertified size fallback")

    real_run = subprocess.run
    for failure in (FileNotFoundError(), subprocess.TimeoutExpired("lean", 10),
                    subprocess.CompletedProcess([], 1, b"ACCEPT\n", b""),
                    subprocess.CompletedProcess([], 0, b"ACCEPT\nREFUSE\n", b"")):
        def fail_checker(cmd, **kwargs):
            if cmd[0] != "lean":
                return real_run(cmd, **kwargs)
            if isinstance(failure, Exception):
                raise failure
            return failure

        with patch.object(opt.subprocess, "run", fail_checker):
            unchanged(module(last), fresh_zero=True)
            result = opt.fold_comparisons(src)
            check(result == opt.fold_comparisons(src) and result[0] == src
                  and "fallback" in result[1]["checks"], "failed checker changed output")
    print("Lean byte-pair refusals and checker failure controls passed")


def launcher():
    source = module(active(b"\0", b"\0"))
    for flag, data, expected in (([], source, source), (["--fresh-zero"], source, module()),
                                 (["--fold-comparisons"], function(b"\x41\0\x41\1\x49\x45"),
                                  function(b"\x41\0\x41\1\x4f"))):
        # Exercise the exclusive writer without storing binaries.
        files = mock_open(read_data=data)
        with patch.object(Path, "open", files), redirect_stdout(StringIO()) as report, \
                patch("sys.argv", ["wasm_opt.py", "in.wasm", "-o", "out.wasm", *flag]):
            opt.main()
        files.assert_called_with("xb")
        files().write.assert_called_once_with(expected)
        check(json.loads(report.getvalue())["output_sha256"] == sha256(expected).hexdigest(),
              "launcher hash mismatch")
    with patch.object(Path, "open", mock_open(read_data=bytes(opt.MAX_BYTES + 1))), \
            redirect_stderr(StringIO()), patch("sys.argv", ["wasm_opt.py", "large.wasm"]):
        try:
            opt.main()
        except SystemExit as err:
            check(err.code == 2, "oversize exit status")
        else:
            raise RuntimeError("oversize CLI input accepted")


# The only inputs to this harness are the seven original, checked fixture files.
# No optimizer output is sent to WebAssembly.Module or WebAssembly.Instance.
REPLAY = r"""
const assert = require('node:assert/strict')
const inputs = JSON.parse(require('node:fs').readFileSync(0, 'utf8'))
const modules = {}
for (const [name, data] of Object.entries(inputs)) {
  const bytes = Buffer.from(data, 'base64')
  assert(WebAssembly.validate(bytes))
  modules[name] = new WebAssembly.Module(bytes)
}
function game(name, dirty = 0) {
  const memory = new WebAssembly.Memory({initial: 1, maximum: 1})
  const bytes = Buffer.from(memory.buffer)
  bytes[6800] = dirty
  const calls = []
  const env = {memory}
  for (const fn of ['blit','diskw','tone','diskr','rect','text']) {
    env[fn] = (...args) => {
      calls.push([fn, ...args])
      return 0
    }
  }
  const instance = new WebAssembly.Instance(modules[name], {env})
  return {bytes, calls, api: instance.exports}
}
assert.equal(game('original', 165).bytes[6800], 0)
assert.equal(game('pilot', 165).bytes[6800], 165)
const games = ['original', 'pilot', 'normal', 'binaryen'].map(name => game(name))
const ref = games[0]
let snapshots = 0, calls = 0, changes = 0
function compare() {
  for (const other of games.slice(1)) {
    assert(other.bytes.equals(ref.bytes), 'memory differs at checkpoint ' + snapshots)
    assert.deepEqual(other.calls, ref.calls)
  }
  calls += ref.calls.length
  snapshots++
  for (const g of games) g.calls.length = 0
}
compare()
for (const g of games) g.api.start()
compare()
const pads = [0,1,0,16,16,0,128,0,32,0,2,0,64,0,128,0]
for (let tick = 0; tick < 120; tick++) {
  const before = Buffer.from(ref.bytes.subarray(6800, 7054))
  for (const g of games) {
    g.bytes[0x16] = pads[tick % pads.length]
    g.api.update()
  }
  if (!before.equals(ref.bytes.subarray(6800, 7054))) changes++
  compare()
}
assert(changes > 0 && calls > 0)
for (const name of ['fib2-O2', 'fib2-Oz', 'fib2-binaryen']) {
  const {fib} = new WebAssembly.Instance(modules[name]).exports
  let a = 1, b = 1
  for (let n = 0; n <= 20; n++) {
    assert.equal(fib(n), a)
    const next = a + b
    a = b
    b = next
  }
}
console.log(JSON.stringify({snapshots, calls, changes, dirtyMismatch: true, fibChecks: 63}))
"""


def measured(transform, data, **options):
    """Keep variable elapsed times out of deterministic interchange reports."""
    checker = opt.require_witness
    elapsed = []

    def timed(*args, **kwargs):
        start = perf_counter_ns()
        checker(*args, **kwargs)
        elapsed.append(perf_counter_ns() - start)

    with patch.object(opt, "require_witness", timed):
        start = perf_counter_ns()
        output, info = transform(data, **options)
        total = perf_counter_ns() - start
    if info["changed"]:
        check(len(elapsed) == 1 and info["checks"]["lean_witness"] is True and
              "WasmCheck.accept_sound" in info["proof_scope"], "missing adoption witness")
        print("Wasm elapsed ns", info["pass"], info["input_sha256"][:12],
              {"lean": elapsed[0], "rest_including_validation": total - elapsed[0]})
    return output, info


def dispatch_sites(blob):
    """Locate changed conditions in decoded body order, excluding locals."""
    reader = opt.Reader(opt.sections(blob)[10][1])
    sites = []
    for body in range(reader.count()):
        _, ops = opt.decode_body(reader.vector())
        for i, op in enumerate(ops):
            if op[0] not in opt.INVERSE:
                continue
            j = i + 1
            while j < len(ops) and ops[j] == b"\x45":
                j += 1
            if j > i + 1 and j < len(ops) and ops[j] == b"\x04\x40":
                sites.append([body, i, op.hex(), j - i - 1])
    reader.finish()
    return sites


def fixtures(root):
    coverage = json.loads(Path(__file__).with_name("coverage.json").read_text())["wasm"]
    files = {}
    for name, (size, digest) in coverage["fixtures"].items():
        with (root / (name + ".wasm")).open("rb") as source:
            data = source.read(size + 1)
        check(len(data) == size and sha256(data).hexdigest() == digest, "fixture mismatch " + name)
        files[name] = data

    original = files["original"]
    unchanged(original)
    output, info = measured(opt.optimize, original, fresh_zero=True)
    check(output == files["pilot"] and info["output_bytes"] == len(output)
          and info["output_sha256"] == sha256(output).hexdigest()
          and info["plan"] == dict(input_sha256=info["input_sha256"], segment_index=2,
                                   offset=6800, length=272), "pilot mismatch")
    for name in ("pilot", "binaryen", "fib2-O2", "fib2-Oz", "fib2-binaryen"):
        unchanged(files[name], fresh_zero=True)
    for name, data in files.items():
        folded, result = measured(opt.fold_comparisons, data)
        expected = coverage["folded"].get(name, coverage["fixtures"][name])
        check([len(folded), sha256(folded).hexdigest()] == expected
              and result["assumptions"] == {"fresh_zero": False}
              and opt.fold_comparisons(folded)[0] == folded, "fold mismatch " + name)
        if name in coverage["folded"]:
            sites = coverage["dispatch_sites"]["inputs"][name]
            check(dispatch_sites(data) == sites and not dispatch_sites(folded)
                  and sum(site[3] for site in sites) == result["plan"]["eqz_removed"],
                  "decoded dispatch positions changed " + name)
        if name == "fib2-Oz":
            header = coverage["fib_header"]
            for module_bytes, side in ((data, "source"), (folded, "target")):
                code = opt.Reader(opt.sections(module_bytes)[10][1])
                check(code.count() == 1, "expected one fib2 body")
                groups, ops = opt.decode_body(code.vector())
                code.finish()
                expected_ops = header[side]
                check(groups.hex() == header["local_groups"] and
                      [op.hex() for op in ops[:len(expected_ops)]] == expected_ops,
                      "fib2 body prefix mismatch " + side)
            match = bytes.fromhex("41 02 49 45 04 40")
            replacement = bytes.fromhex("41 02 4f 04 40")
            check(data.count(match) == folded.count(replacement) == 1, "fib2 unsigned order")
            refused_pair(data, folded.replace(replacement, bytes.fromhex("41 02 4e 04 40")))
            refused_pair(data, folded.replace(replacement, bytes.fromhex("41 03 4f 04 40")))
            arm = bytes.fromhex("20 00 41 02 6b 10 00")
            check(folded.count(arm) == 1 and "identical dispatch" in result["proof_scope"],
                  "missing fib2 dispatch or arm")
            refused_pair(data, folded.replace(arm, bytes.fromhex("20 00 41 01 6b 10 00")))
    print("Wasm sizes", {name: len(data) for name, data in files.items()})
    print(json.dumps(info, sort_keys=True))
    inputs = {name: b64encode(data).decode("ascii") for name, data in files.items()}
    trace = subprocess.run(["node", "-e", REPLAY], input=json.dumps(inputs), text=True,
                           capture_output=True, timeout=10)
    check(trace.returncode == 0, "pinned replay failed: " + trace.stderr[:500])
    actual = json.loads(trace.stdout)
    check(actual == coverage["trace"], "pinned trace drift")
    print("Pinned replay", actual)


def smoke():
    controls()
    comparisons()
    dispatch_controls()
    header_controls()
    witnesses()
    launcher()
    root = os.environ.get("SLOPROVE_WASM_FIXTURES")
    if root is None:
        print("Optional pinned Wasm replay skipped, SLOPROVE_WASM_FIXTURES unset")
    else:
        fixtures(Path(root))


if __name__ == "__main__":
    smoke()
