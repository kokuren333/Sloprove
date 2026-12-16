// Synthetic host controls. No game, compilation or external files required.
import assert from 'node:assert/strict';
import { checkInterface, compare, host, pin, readPinned, requireFresh } from './watris-host.mjs';

const imports = ['blit', 'text', 'rect', 'diskw', 'diskr', 'tone']
  .map(name => ({ module: 'env', kind: 'function', name }));
imports.push({ module: 'env', kind: 'memory', name: 'memory' });
const exports = ['start', 'update'].map(name => ({ kind: 'function', name }));
checkInterface(imports, exports);
for (const entry of [{ module: 'other' }, { kind: 'global' }, { name: 'trace' }, imports[1]]) {
  assert.throws(() => checkInterface([{ ...imports[0], ...entry }, ...imports.slice(1)], exports));
}
assert.throws(() => checkInterface(imports.slice(1), exports));
assert.throws(() => checkInterface(imports, exports.slice(1)));
assert.throws(() => pin('unknown', Buffer.alloc(0)), /unknown variant/);
for (const [name, size] of Object.entries({ original: 2987, pilot: 2708, normal: 2980, binaryen: 2699 })) {
  assert.throws(() => pin(name, Buffer.alloc(size)), /hash mismatch/);
  assert.throws(() => pin(name, Buffer.alloc(size + 1)), /size mismatch/);
  if (process.argv[2] === '--pins') {
    const { bytes } = readPinned(process.env.SLOPROVE_WASM_FIXTURES, name);
    bytes[size - 1] ^= 1;
    assert.throws(() => pin(name, bytes), /hash mismatch/);
  }
}

const { ram, env, calls } = host();
requireFresh(ram);
assert.throws(() => env.memory.grow(1), RangeError);
for (const i of [0, 6800, 7071, 65535]) {
  ram[i] = 1;
  assert.throws(() => requireFresh(ram), /nonzero host/);
  ram[i] = 0;
}
ram.set([65, 66, 0, 67], 200);
env.text(200, 2, 3);
env.blit(200, 0, 0, 5, 2, 0);
env.blit(200, 0, 0, 5, 2, 1);
ram.fill(0);
assert.deepEqual(calls.map(c => c[3]), ['414200', '4142', '414200']);
ram.fill(1, 300, 556);
assert.throws(() => env.text(300, 0, 0), /unterminated/);
assert.throws(() => env.blit(65535, 0, 0, 8, 1, 1), /bounds/);
assert.throws(() => env.blit(200, 0, 0, 161, 1, 0), /invalid blit/);
assert.throws(() => env.diskw(-1, 1), /bounds/);
assert.throws(() => env.diskr(65535, 2), /bounds/);
assert.throws(() => env.diskr(200, -1), /invalid/);
assert.equal(env.diskw(300, 2048), 1024);
assert.equal(env.diskr(1500, 2048), 1024);
assert.equal(env.diskw(300, 2), 2);
ram.fill(5, 300, 303);
assert.equal(env.diskr(300, 3), 2);
assert.deepEqual([...ram.subarray(300, 303)], [1, 1, 5]);
assert.deepEqual(calls.at(-1), ['diskr', [300, 3], 2, '0101']);
while (calls.length < 256) env.tone(1, 2, 3, 4);
assert.throws(() => env.tone(1, 2, 3, 4), /call limit/);

// Alter just one observation, restoring RAM before comparison for call tests.
const a = host(), b = host();
compare(a, b);
b.ram[65535] = 1;
assert.throws(() => compare(a, b), /memory mismatch/);
b.ram[65535] = 0;
b.disk[0] = 2;
assert.throws(() => compare(a, b), /disk mismatch/);
b.disk[0] = 1;
for (const emit of [
  (h, i) => h.env.rect(3, i, 1, 2),
  (h, i) => h.env.tone(1, 2, 3, i),
  (h, i) => { h.ram[20] = i; h.env.rect(0, 0, 1, 1); },
  (h, i) => { h.ram[4] = i; h.env.text(100, 0, 0); },
  (h, i) => { h.ram[100] = i; h.env.text(100, 0, 0); },
  (h, i) => { h.ram[107] = i; h.env.blit(100, 0, 0, 8, 8, 0); },
  (h, i) => { h.env.diskr(200, 4); h.calls[0][2] = i; },
  (h, i) => { h.env.tone(1, 2, 3, 4); h.env.text(100, 0, 0); if (i === 2) h.calls.reverse(); },
]) {
  emit(a, 1);
  emit(b, 2);
  for (const h of [a, b]) h.ram.fill(0);
  assert.throws(() => compare(a, b), /call mismatch/);
  a.calls.length = b.calls.length = 0;
  compare(a, b);
}
