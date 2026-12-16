import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { cpus } from 'node:os';

const entries = Object.fromEntries(['ref', 'opt', 'wrong', 'larger'].map(name => {
  const bytes = readFileSync(new URL(`./${name}.wasm`, import.meta.url));
  assert.ok(WebAssembly.validate(bytes));
  const mod = new WebAssembly.Module(bytes);
  assert.deepEqual(WebAssembly.Module.imports(mod), []);
  assert.deepEqual(WebAssembly.Module.exports(mod), [{ name: 'f', kind: 'function' }]);
  return [name, {
    f: new WebAssembly.Instance(mod).exports.f,
    bytes: bytes.length,
    sha256: createHash('sha256').update(bytes).digest('hex'),
  }];
}));
let seed = 0xc3e64db5;
function xorshift() {
  seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return seed;
}
const edges = [0,1,-1,2,-2,3,-3,46340,46341,-46341,65535,65536,-65536,
               -2147483648,-2147483647,2147483646,2147483647];
const xs = Int32Array.from([...edges, ...Array.from({length: 65536}, xorshift)]);
for (const x of xs) {
  for (const key of ['ref', 'opt', 'larger']) assert.equal(entries[key].f(x), x & 1, `${key} x=${x}`);
}
assert.equal(entries.ref.f(1), 1);
assert.equal(entries.wrong.f(1), 0);
const meta = Object.fromEntries(Object.entries(entries).map(([name, {bytes, sha256}]) =>
  [name, {bytes, sha256}]));
console.log(JSON.stringify({ node: process.version, v8: process.versions.v8, arch: process.arch,
  cpu: cpus()[0].model, checkedInputs: xs.length, counterexample: {x: 1, ref: 1, wrong: 0}, meta }));
if (process.argv.includes('--smoke')) process.exit(0);

// Calls real Wasm exports directly from Node. Creation/IO/array generation
// are outside timed sections. JS↔Wasm call and loop costs are included.
const traversals = 32, n = traversals * xs.length;
const expected = traversals * xs.reduce((sum, x) => sum + (x & 1), 0);
function sample(f) {
  let sum = 0;
  const start = process.hrtime.bigint();
  for (let r = 0; r < traversals; r++) {
    for (let i = 0; i < xs.length; i++) sum += f(xs[i]);
  }
  const elapsed = Number(process.hrtime.bigint() - start);
  assert.equal(sum, expected);
  return elapsed / n;
}
const seq = Array.from({length: 12}, () => ['AB','BA']).flat();
for (let i = seq.length - 1; i > 0; i--) {
  const j = (xorshift() >>> 0) % (i + 1);
  [seq[i], seq[j]] = [seq[j], seq[i]];
}
const fns = { A: entries.ref.f, B: entries.opt.f };
for (const k of ['A','B','B','A','B','A','A','B']) sample(fns[k]);
const paired = seq.map(order => {
  const out = {order};
  for (const k of order) out[k] = sample(fns[k]);
  return out;
});
const median = v => {
  const s = [...v].sort((a,b) => a - b);
  return (s[Math.floor((s.length - 1) / 2)] + s[Math.floor(s.length / 2)]) / 2;
};
const ratios = paired.map(p => p.A / p.B);
console.log(JSON.stringify({ nCallsPerSample: n, warmupCallsPerVariant: 4*n, mediansNsPerCall: {
  ref: median(paired.map(p => p.A)), opt: median(paired.map(p => p.B)) },
  pairedMedianSpeedup: median(ratios), optFasterPairs: ratios.filter(r => r > 1).length,
  ratioMin: Math.min(...ratios), ratioMax: Math.max(...ratios), paired }));
