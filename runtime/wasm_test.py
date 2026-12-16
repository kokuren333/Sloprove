"""Byte controls plus optional SHA-pinned execution. Only the seven known builds run."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import wasm_ir as wasm


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def refused(fn, *args, reason=None, **kwargs):
    try:
        fn(*args, **kwargs)
    except wasm.Refused as error:
        if reason and reason not in str(error).split(","):
            raise
        return
    raise RuntimeError(f"expected refusal for {reason}")


def section(tag, payload):
    return bytes([tag]) + wasm.encode(len(payload)) + payload


def record(offset, data):
    return b"\0A" + wasm.encode(offset, 64) + b"\x0b" + wasm.encode(len(data)) + data


MEMORY = section(5, b"\1\1\1\2")
PREFIX = wasm.MAGIC + MEMORY
ZERO = record(64, b"\0")
TAIL = section(11, b"\1" + ZERO)
SUFFIX = section(0, b"\x0ftarget_features\0")


def data_controls():
    # Pin each boundary independently of the encoder used to construct records.
    for signed, value, digits in [
        (True, 63, "3f"), (True, 64, "c0 00"),
        (False, 127, "7f"), (False, 128, "80 01"),
        (True, 8191, "ff 3f"), (True, 8192, "80 c0 00"),
        (True, 2**31 - 1, "ff ff ff ff 07"), (False, 2**32 - 1, "ff ff ff ff 0f"),
    ]:
        raw = bytes.fromhex(digits)
        check(wasm.encode(value, 64 if signed else 128) == raw, "LEB encoding changed")
        reader = wasm.Reader(raw + SUFFIX)
        check(reader.number(signed) == value and reader.pos == len(raw), "LEB value or suffix")
    check(wasm.Reader(b"\x40").number(True) == -64, "signed terminal")

    # Maximum positive offset with a one-byte cut ending exactly at 2 GiB.
    # Validate both modules without instantiating or allocating guest memory.
    before = wasm.MAGIC + section(5, b"\1\0\x80\x80\2")
    kept = (record(63, bytes(127)) + record(64, bytes(128)) +
            record(8191, b"x") + record(8192, b"y") + record(0, b"") * 59)
    cut = record(2**31 - 1, b"\0")
    src = before + section(11, b"\x40" + kept + cut) + SUFFIX
    dst = before + section(11, b"\x3f" + kept) + SUFFIX
    output, report = wasm.process(src, elide=True, fresh_zero=True)
    check(output == dst and report["checks"]["removed_index"] == 63 and
          report["checks"]["lean_min_bytes"] == 2**31, "64-record boundary")
    print("Wasm data controls passed including eight LEB boundaries and 64 records")


def memory_controls():
    empty = section(11, b"\0")
    names = b"\3env\6memory"
    one = b"\2\1\1\1"

    def imported(descriptor):
        return wasm.MAGIC + section(2, b"\1" + names + descriptor)

    original = imported(one)
    out, report = wasm.process(original + TAIL, elide=True, fresh_zero=True)
    check(out == original + empty and report["checks"]["lean_min_bytes"] == 65536,
          "one-page import")
    # Two-byte section length and minimum, no maximum, descriptor-like name
    # bytes and a function after the memory. No memory is allocated here.
    types = section(1, b"\1\x60\0\0")
    func = b"\3env" + wasm.encode(256) + one * 64 + b"\0\0"
    many = wasm.MAGIC + types + section(2, b"\2" + names + b"\2\0\x80\1" + func)
    out, report = wasm.process(many + TAIL, elide=True, fresh_zero=True)
    check(out == many + empty and report["checks"]["lean_min_bytes"] == 128 * 65536,
          "multibyte minimum or import length")

    # Reach the input, section, import, LEB and page caps together. The
    # 4 GiB byte bound is arithmetic only. The custom section has a 3-byte size.
    padded_func = b"\0\0\0" + b"\x80"*4 + b"\0"
    memory = names + b"\2\1" + wasm.encode(65536)*2
    imports = section(2, wasm.encode(256) + padded_func*255 + memory)
    before = wasm.MAGIC + SUFFIX*28 + types + imports
    custom = b"\x0ftarget_features"
    padding = 65536 - len(before) - len(TAIL) - len(custom) - 4
    before += section(0, custom + bytes(padding))
    out, report = wasm.process(before + TAIL, elide=True, fresh_zero=True)
    check(report["input_bytes"] == 65536 and len(report["ir"]["sections"]) == 32 and
          len(report["ir"]["imports"]) == 256 and report["checks"]["lean_min_bytes"] == 2**32
          and out == before + empty, "memory decoder limits")

    # Submit consistent byte pairs directly to Lean, even for prefixes the
    # Python parser won't admit. Only the memory or boundary claim is false.
    def proposed(before):
        data = wasm.Section(11, len(before), TAIL[:2], TAIL[2:])
        cut = wasm.Segment(data.body + 1, ZERO[:-1], 64, ZERO[-1:])
        claim = wasm.Module(sections=[data], segments=[cut], memory={"min_bytes": 65536})
        wasm.check_frame(claim, before + TAIL, before + empty)

    def reject(before):
        refused(proposed, before, reason="lean_frame_refused")

    proposed(original)
    minimum_zero = imported(b"\2\1\0\1")
    wasm.validate(minimum_zero + TAIL)
    refused(wasm.parse, minimum_zero + TAIL, reason="data_bounds")
    reject(minimum_zero)
    reject(imported(b"\2\1\2\2"))  # Require exact agreement even for an underestimate.
    reject(imported(b"\2\1\1"))    # Missing maximum before the next section.
    reject(imported(b"\2\3\1\1"))  # Shared
    reject(imported(b"\2\5\1\1"))  # Memory64
    reject(imported(b"\2\x09\1\1\0"))  # Custom page size
    reject(imported(one + b"\0"))  # Extra byte after the import vector
    reject(original + MEMORY)       # Imported and defined
    reject(wasm.MAGIC + types + section(2, b"\1" + func))  # Name only
    reject(PREFIX + section(0, b"\0" + TAIL)[:-len(TAIL)])  # Cut inside a custom section
    print("Wasm memory controls passed including ten direct Lean refusals")


def controls():
    # The cut shortens the data section length LEB from two bytes to one.
    kept = record(61, b"abc") + record(184, b"d")
    source = PREFIX + section(11, b"\3" + kept + record(64, bytes(120))) + SUFFIX
    target = PREFIX + section(11, b"\2" + kept) + SUFFIX
    output, report = wasm.process(source, fresh_zero=True, elide=True, snapshot=bytes(65536))
    check(output == target and report["checks"]["lean_frame"] and
          report["checks"]["snapshot_checked"], "changed size prefix or adjacent record")
    ir = wasm.parse(source)
    # Keep a valid module and corrupt only the retained payload.
    changed = target.replace(b"abc", b"abd")
    wasm.validate(changed)
    refused(wasm.check_frame, ir, source, changed, reason="lean_frame_refused")
    refused(wasm.check_frame, ir, source[:-1] + b"\1", target, reason="lean_frame_refused")
    refused(wasm.process, source, elide=True, reason="fresh_zero_required")
    for index in (64, 183):
        dirty = bytearray(65536)
        dirty[index] = 255
        refused(wasm.process, source, elide=True, fresh_zero=True, snapshot=dirty,
                reason="host_range_not_fresh")

    for stop in range(len(source)):
        # A prefix ending exactly between sections can itself be a valid module.
        if stop not in {8, *(s.end for s in ir.sections)}:
            refused(wasm.parse, source[:stop])
    invalid = [
        (wasm.MAGIC[:-1] + b"\1", "expected_wasm_v1"),
        (bytes(65537), "input_limit"),
        (PREFIX + b"\x0b\x80\x80\x80\x80\x10", "leb_overflow"),
        (PREFIX + b"\x0b" + b"\x80"*5 + b"\0", "leb_too_long"),
        (PREFIX + MEMORY, "section_order"),
        (PREFIX + section(3, b"\0"), "section_order"),
        (PREFIX + section(4, b"\0"), "unsupported_section"),
        (PREFIX + SUFFIX*32, "section_limit"),
        (PREFIX + section(0, b"\1\xff"), "invalid_name"),
        (PREFIX + section(11, b"A"), "vector_limit"),
        (wasm.MAGIC + section(5, b"\1\1\2\1"), "memory_limits"),
        (wasm.MAGIC + section(5, b"\1\3\1\1"), "unsupported_memory"),
        (wasm.MAGIC + section(5, b"\2\0\1\0\1"), "multiple_memories"),
        (wasm.MAGIC + TAIL, "data_bounds"),
        (PREFIX + section(11, b"\1\1\1\0"), "expected_active_memory_zero"),
        (PREFIX + section(11, b"\1\2\0" + ZERO[1:]), "expected_active_memory_zero"),
        (PREFIX + section(11, b"\1\0\x23\0\x0b\1\0"), "expected_i32_const"),
        (PREFIX + section(11, b"\1\0A\0A\0\x6a\x0b\1\0"), "unsupported_expression"),
        (PREFIX + section(11, b"\1\0A\x7f\x0b\1\0"), "data_bounds"),
        (PREFIX + section(11, b"\1\0A" + b"\x80"*4 + b"\x08\x0b\1\0"), "leb_overflow"),
        (PREFIX + section(11, b"\1" + ZERO[:-1]) + SUFFIX, "truncated"),
        (PREFIX + section(11, b"\0\0"), "section_trailing_bytes"),
        (PREFIX + section(11, b"\1" + record(65536, b"\0")), "data_bounds"),
        (PREFIX + section(11, b"\2" + record(65537, b"") + ZERO), "data_bounds"),
    ]
    for data, reason in invalid:
        refused(wasm.parse, data, reason=reason)
    for data, reason in [
        (PREFIX, "no_active_data"),
        (PREFIX + section(11, b"\1" + record(0, b"")), "expected_nonempty_zero_tail"),
        (PREFIX + section(11, b"\2" + ZERO + record(4, b"x")), "expected_nonempty_zero_tail"),
        (PREFIX + section(11, b"\2" + record(63, b"xx") + ZERO), "prior_overlap"),
        (PREFIX + section(11, b"\2" + ZERO*2), "prior_overlap"),
        (PREFIX + TAIL + section(0, b"\4name"), "unknown_custom_metadata"),
        (PREFIX + section(11, b"\x81\0" + ZERO), "noncanonical_data_frame"),
        (PREFIX + section(11, b"\1\0A\xc0\x80\0\x0b\1\0"), "noncanonical_data_frame"),
        (PREFIX + section(11, b"\1\0A\xc0\0\x0b\x81\0\0"), "noncanonical_data_frame"),
    ]:
        copy, info = wasm.process(data, fresh_zero=True)
        check(copy == data and reason in info["unsupported"], "round trip or eligibility changed")
        refused(wasm.process, data, elide=True, fresh_zero=True, reason=reason)

    funcs = wasm.MAGIC + section(1, b"\1\x60\0\0") + section(3, b"\1\0") + MEMORY

    def body(ops):
        expr = b"\0" + ops + b"\x0b"
        return section(10, b"\1" + wasm.encode(len(expr)) + expr)

    for ops in (b"\xfc\x09\0", b"A\0"*3 + b"\xfc\x08\0\0"):
        consumer = funcs + section(12, b"\1") + body(ops) + TAIL
        wasm.validate(consumer)
        refused(wasm.parse, consumer, reason="data_count_or_consumers")
        refused(wasm.process, funcs + body(ops) + TAIL, elide=True, fresh_zero=True,
                reason="engine_validation_failed")
    # The same bytes as data.drop can be an immediate in a valid opaque body.
    opaque = funcs + body(b"A\xfc\x09\x1a") + TAIL
    emitted, _ = wasm.process(opaque, elide=True, fresh_zero=True)
    check(emitted == opaque[:-len(TAIL)] + section(11, b"\0"), "opaque immediate changed")
    refused(wasm.process, funcs + body(b"\xff") + TAIL, reason="engine_validation_failed")
    with tempfile.TemporaryDirectory(dir=wasm.ROOT / "runtime") as tmp:
        src, dst = Path(tmp) / "source", Path(tmp) / "copy"
        src.write_bytes(source)
        cmd = [sys.executable, "-B", "runtime/wasm_ir.py", src]

        def cli(*options):
            return subprocess.run([*cmd, *options], cwd=wasm.ROOT, capture_output=True, timeout=25)

        fail = cli("--elide-zero-active", "-o", dst)
        check(fail.returncode == 2 and not fail.stdout and not dst.exists() and
              "fresh_zero_required" in json.loads(fail.stderr)["unsupported"], "unasserted CLI cut")
        first = cli("-o", dst)
        check(first.returncode == 0 and dst.read_bytes() == source and cli().stdout == first.stdout,
              "round trip CLI or deterministic JSON")
        check(cli("-o", src).returncode == 2 and src.read_bytes() == source, "input collision")
        cut = Path(tmp) / "result"
        accepted = cli("--elide-zero-active", "--fresh-zero", "-o", cut)
        check(accepted.returncode == 0 and cut.read_bytes() == target and
              json.loads(accepted.stdout)["output_sha256"] == wasm.digest(target), "CLI cut")
    print("Wasm controls passed including", len(invalid), "malformed or unsupported layouts")


# Compare complete observations in lockstep, with a separate memory and disk per build.
REPLAY = r"""
const assert = require('node:assert/strict');
const bytes = JSON.parse(require('fs').readFileSync(0, 'utf8'));
const compile = name => new WebAssembly.Module(Buffer.from(bytes[name], 'hex'));
const games = ['original', 'pilot', 'normal', 'binaryen'].map(compile);
function boot(module, seed = 0) {
  const memory = new WebAssembly.Memory({initial: 1, maximum: 1});
  const ram = Buffer.from(memory.buffer);
  ram[6800] = seed;
  const state = {ram, disk: Buffer.alloc(4), calls: []};
  state.disk.writeUInt32LE(1);
  const env = {memory};
  for (const op of ['rect', 'tone', 'text', 'blit', 'diskr', 'diskw']) {
    env[op] = (...args) => {
      assert(state.calls.length < 1024);
      const [ptr, size] = args;
      let n = 0, result;
      if (op === 'text') {
        const end = ram.indexOf(0, ptr);
        assert(end >= ptr);
        n = end - ptr + 1;
      }
      if (op === 'blit') n = Math.ceil(args[3] * args[4] * (1 + (args[5] & 1)) / 8);
      if (op === 'diskr' || op === 'diskw') {
        assert(size >= 0 && size <= 1024);
        result = n = op === 'diskr' ? Math.min(size, state.disk.length) : size;
      }
      if (n) assert(ptr >= 0 && n >= 0 && ptr + n <= ram.length);
      if (op === 'diskr') state.disk.copy(ram, ptr, 0, n);
      if (op === 'diskw') state.disk = Buffer.from(ram.subarray(ptr, ptr+n));
      state.calls.push([op, args, result, ram.readUInt16LE(20),
                        n ? ram.toString('hex', ptr, ptr+n) : '']);
      return result;
    };
  }
  state.api = new WebAssembly.Instance(module, {env}).exports;
  return state;
}
const dirty = games.slice(0, 2).map(m => boot(m, 255).ram);
assert.equal(dirty[0][6800], 0);
assert.equal(dirty[1][6800], 255);
dirty[1][6800] = 0;
assert(dirty[0].equals(dirty[1]));
let checkpoints = 0, calls = 0;
const finals = [];
for (const active of [false, true]) {
  const runs = games.map(m => boot(m));
  const base = runs[0];
  function compare() {
    for (const other of runs.slice(1)) {
      assert(base.ram.equals(other.ram) && base.disk.equals(other.disk));
      assert.deepEqual(base.calls, other.calls);
    }
    calls += base.calls.length;
    for (const run of runs) run.calls.length = 0;
    checkpoints++;
  }
  compare();
  const initial = Buffer.from(base.ram);
  for (const run of runs) run.api.start();
  assert(!initial.equals(base.ram) && base.calls.some(e => e[0] === 'diskr' && e[2] === 4));
  compare();
  const started = Buffer.from(base.ram.subarray(6800, 7072));
  for (let i = 0; i < 128; i++) {
    for (const run of runs) {
      run.ram[22] = active ? [16,0,128,0,32,0,1,0,128,0,2,0][i%12] : 0;
      run.ram.fill(0, 160, 6560);
      run.api.update();
    }
    compare();
  }
  const state = base.ram.subarray(6800,7072);
  assert(!started.equals(state));
  finals.push(state);
}
const different = finals[0].reduce((n,b,i) => n + (b !== finals[1][i]), 0);
assert(different > 0);
for (const name of ['fib2-O2', 'fib2-Oz', 'fib2-binaryen']) {
  const {fib} = new WebAssembly.Instance(compile(name)).exports;
  let a = 1, b = 1;
  for (let i = 0; i <= 18; i++) {
    assert.equal(fib(i), a);
    [a,b] = [b,a+b];
  }
}
console.log(JSON.stringify({checkpoints, calls, different, dirty:[0,255], fib:57}));
"""


def pinned(coverage):
    location = os.environ.get("SLOPROVE_WASM_FIXTURES")
    root = Path(location) if location else Path.home() / "slop-astra" / "wasm-pilot"
    if not root.exists():
        print("optional pinned Wasm fixtures absent")
        return
    builds = {}
    for name, pin in coverage["sha256"].items():
        data = wasm.read_file(root / (name + ".wasm"))
        check(wasm.digest(data) == pin, "unexpected fixture digest")
        copy, report = wasm.process(data)
        check(copy == data and report["checks"]["lean_min_bytes"] is None, "fixture round trip")
        if name.startswith("fib2-"):
            check(report["ir"]["memory"]["min_pages"] == 2 and
                  report["unsupported"] == ["fresh_zero_required", "no_active_data"],
                  "fib2 expected no data")
        builds[name] = data
    original = builds["original"]
    dirty = bytearray(65536)
    dirty[6800] = 255
    refused(wasm.process, original, fresh_zero=True, elide=True, snapshot=dirty,
            reason="host_range_not_fresh")
    output, report = wasm.process(original, fresh_zero=True, elide=True, snapshot=bytes(65536))
    check(output == builds["pilot"] and report["checks"]["removed_index"] == 2 and
          report["saved_bytes"] == 279 and report["pass"] == coverage["pass"] and
          report["schema"] == coverage["schema"], "Watris output changed")
    ir = report["ir"]
    check(original[128:132] == b"\2\1\1\1" and
          ir["imports"][-1] == dict(module="env", name="memory", kind="memory") and
          report["checks"]["lean_min_bytes"] == 65536, "Watris memory declaration")
    # Change only the encoded minimum on both sides, retain the one-page
    # proposal and the exact data frame. Neither mutation is instantiated.
    def zero_pages(data):
        return data[:130] + b"\0" + data[131:]

    refused(wasm.check_frame, wasm.parse(original), zero_pages(original), zero_pages(output),
            reason="lean_frame_refused")
    check([(s["offset"], s["bytes"]) for s in ir["segments"]] ==
          [(6560, 169), (6736, 56), (6800, 272)] and
          ir["segments"][2]["payload_range"] == [2640, 2912] and
          ir["memory"] == dict(imported=True, min_pages=1, max_pages=1, min_bytes=65536)
          and [e["name"] for e in ir["exports"]] == ["start", "update"] and
          len(ir["imports"]) == 7 and len(ir["opaque_body_ranges"]) == 9, "Watris IR")
    # Equality above binds the actual checked bytes to the authorized execution pin.
    builds["pilot"] = output
    replay = subprocess.run(["node", "-e", REPLAY], input=json.dumps(
        {name: data.hex() for name, data in builds.items()}).encode(), capture_output=True,
        timeout=15, env={"PATH": os.environ["PATH"]}, check=True)
    result = json.loads(replay.stdout)
    check(result["checkpoints"] == 260 and result["calls"] > 0, "incomplete replay")
    print("Wasm pinned bytes", {k: len(v) for k, v in builds.items()}, result)


def run():
    coverage = json.loads(Path(__file__).with_name("coverage.json").read_text())["wasm_ir"]
    check(coverage["limits"] == wasm.LIMITS, "Wasm coverage limits changed")
    controls()
    data_controls()
    memory_controls()
    pinned(coverage)
