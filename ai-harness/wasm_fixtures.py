"""Read-only validation and bounded differential replay of supervisor fixtures."""
import json
import os
from pathlib import Path
import subprocess

from wasm_check import MAX_BYTES, PINS, digest, require


def load(root):
    modules = {}
    for name, expected in PINS.items():
        with (root / (name + ".wasm")).open("rb") as src:
            data = src.read(MAX_BYTES + 1)
        require(len(data) <= MAX_BYTES and digest(data) == expected, "fixture mismatch")
        modules[name] = data
    return modules


# Fixed observer. Only pinned bytes reach the engine. No proposal is an input.
OBSERVER = r"""
const assert = require('node:assert/strict');
const files = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
const modules = {};
for (const [name, hex] of Object.entries(files)) {
  const data = Buffer.from(hex, 'hex');
  assert(WebAssembly.validate(data));
  modules[name] = new WebAssembly.Module(data);
}

function game(mod, dirty) {
  const memory = new WebAssembly.Memory({initial:1, maximum:1});
  const bytes = Buffer.from(memory.buffer);
  if (dirty) bytes[6800] = 1;
  let disk = Buffer.alloc(0);
  const calls = [];
  const env = {memory};
  for (const name of ['blit','diskw','tone','diskr','rect','text']) {
    env[name] = (...args) => {
      assert(calls.length < 128);
      const before = Buffer.from(bytes);
      let result;
      if (name === 'diskw' || name === 'diskr') {
        const [p, size] = args;
        assert(p >= 0 && size >= 0 && p + size <= bytes.length && size <= 1024);
        if (name === 'diskw') {
          disk = Buffer.from(bytes.subarray(p, p + size));
          result = size;
        } else {
          result = disk.copy(bytes, p, 0, Math.min(size, disk.length));
        }
      }
      calls.push([name, args, before, result, Buffer.from(bytes), disk]);
      return result;
    };
  }
  const instance = new WebAssembly.Instance(mod, {env});
  return {bytes, step(frame) {
    let result;
    if (frame === -1) result = instance.exports.start();
    if (frame >= 0) {
      bytes[0x16] = frame % 8 === 0 ? 1 : 0;
      result = instance.exports.update();
    }
    return {result, calls:calls.splice(0), bytes, disk};
  }};
}

const a = game(modules.original, false), b = game(modules.pilot, false);
const changed = new Set();
let calls = 0, baseline;
for (let frame = -2; frame < 32; frame++) {
  const x = a.step(frame), y = b.step(frame);
  assert.deepStrictEqual(x, y);
  calls += x.calls.length;
  if (frame === -1) baseline = Buffer.from(x.bytes);
  if (frame >= 0) {
    for (let i = 6800; i < 7072; i++) if (x.bytes[i] !== baseline[i]) changed.add(i);
  }
}
assert(calls > 0 && changed.size > 0);
const left = game(modules.original, true).bytes;
const right = game(modules.pilot, true).bytes;
assert.equal(left[6800], 0);
assert.equal(right[6800], 1);
right[6800] = 0;
assert.deepStrictEqual(left, right);
console.log(JSON.stringify({validated:Object.keys(modules).length, checkpoints:34,
  calls, changed_after_start:changed.size, dirty_difference_offset:6800}));
"""


def preflight():
    root = Path(os.environ.get("SLOPROVE_WASM_FIXTURES") or
                Path.home() / "slop-astra" / "wasm-pilot")
    modules = load(root)
    result = subprocess.run(
        ["node", "-e", OBSERVER], env={"PATH": os.environ["PATH"]}, timeout=10,
        input=json.dumps({k: v.hex() for k, v in modules.items()}).encode(),
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=True)
    return modules, json.loads(result.stdout)
