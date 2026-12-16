// Headless WASM-4 subset. Keep snapshots private until the four runs agree.
import { createHash } from 'node:crypto';
import { closeSync, constants, fstatSync, openSync, readSync } from 'node:fs';
import { join } from 'node:path';

const pins = {
  original: [2987, '86704bb0cd1c6f56d6f3de0c49af77a6011a15ad0e545132535894e470b1eca2'],
  pilot: [2708, 'b04b9be52dbda4c9902390048450db0cbb6c22d25d7a4e6a7d6751ea44f29f74'],
  normal: [2980, 'f663079d958225b7aa4dac92302df177cb700d66b3a294aeb9c1940a28186ea0'],
  binaryen: [2699, '0aa0223b66c5e3f59e14c1bdad6e1457f95690aa7acd549d7eaff3e5dcae9d03'],
};

export function check(ok, reason) {
  if (!ok) throw new Error(reason);
}

export function pin(name, bytes) {
  check(Object.hasOwn(pins, name), 'unknown variant');
  const [size, digest] = pins[name];
  check(bytes.length === size, 'size mismatch');
  const sha256 = createHash('sha256').update(bytes).digest('hex');
  check(sha256 === digest, 'hash mismatch');
  return { bytes: bytes.length, sha256 };
}

export function readPinned(dir, name) {
  check(Object.hasOwn(pins, name), 'unknown variant');
  const fd = openSync(join(dir, name + '.wasm'),
    constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const stat = fstatSync(fd);
    check(stat.isFile() && stat.size === pins[name][0], 'invalid fixture');
    const buffer = Buffer.alloc(stat.size + 1);
    const bytes = buffer.subarray(0, readSync(fd, buffer));
    return { name, bytes, info: pin(name, bytes) };
  } finally {
    closeSync(fd);
  }
}

const functions = ['blit', 'diskr', 'diskw', 'rect', 'text', 'tone'];
export function checkInterface(imports, exports) {
  const names = imports.map(i => [i.module, i.kind, i.name].join('/')).sort();
  const expected = [...functions.map(f => 'env/function/' + f), 'env/memory/memory'];
  check(JSON.stringify(names) === JSON.stringify(expected), 'unexpected imports');
  check(exports.length === 2 && ['start', 'update'].every(name =>
    exports.some(e => e.name === name && e.kind === 'function')), 'unexpected exports');
}

export function load(dir) {
  const files = Object.keys(pins).map(name => readPinned(dir, name));
  // No compilation until every file is authenticated. Compile the same buffers.
  return files.map(({ name, bytes, info }) => {
    const module = new WebAssembly.Module(bytes);
    checkInterface(WebAssembly.Module.imports(module), WebAssembly.Module.exports(module));
    return { name, module, info };
  });
}

export function host() {
  const memory = new WebAssembly.Memory({ initial: 1, maximum: 1 });
  const ram = Buffer.from(memory.buffer);
  let disk = Buffer.from([1, 0, 0, 0]);
  const calls = [];
  function span(p, n) {
    check(p >= 0 && n >= 0 && p + n <= ram.length, 'out of bounds');
    return ram.subarray(p, p + n);
  }
  function record(...event) {
    check(calls.length < 256, 'call limit');
    calls.push(event);
  }
  function draw(name, args, data) {
    record(name, args, ram.subarray(4, 22).toString('hex'), data.toString('hex'));
  }
  const env = {
    memory,
    blit(...args) {
      const [p, , , w, h, flags] = args;
      check(w > 0 && w <= 160 && h > 0 && h <= 160 && !(flags & ~15), 'invalid blit');
      draw('blit', args, span(p, Math.ceil(w * h * (1 + (flags & 1)) / 8)));
    },
    rect(...args) { draw('rect', args, Buffer.alloc(0)); },
    text(...args) {
      const [p] = args;
      const end = span(p, Math.min(256, ram.length - p)).indexOf(0);
      check(end >= 0, 'unterminated text');
      draw('text', args, span(p, end + 1));
    },
    tone(...args) { record('tone', args); },
    diskr(p, n) {
      check(n >= 0, 'invalid disk size');
      const data = disk.subarray(0, Math.min(n, disk.length));
      span(p, data.length).set(data);
      record('diskr', [p, n], data.length, data.toString('hex'));
      return data.length;
    },
    diskw(p, n) {
      disk = Buffer.from(span(p, Math.min(n, 1024)));
      record('diskw', [p, n], disk.length, disk.toString('hex'));
      return disk.length;
    },
  };
  return { env, ram, calls, get disk() { return disk; } };
}

export function compare(a, b) {
  check(a.ram.length === 65536 && a.ram.equals(b.ram), 'memory mismatch');
  check(JSON.stringify(a.calls) === JSON.stringify(b.calls), 'call mismatch');
  check(a.disk.equals(b.disk), 'disk mismatch');
}

export function requireFresh(ram) {
  check(ram.length === 65536 && !ram.some(byte => byte !== 0), 'nonzero host');
}
