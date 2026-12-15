# 2026-12-15 · Closing the Wasm sum exit under constant folding

**Question.** Can three signed LEB128 bytes represent every result accepted
by the existing 123-byte sum body and hosted replay, without changing
earlier successful outputs or losing the byte minimum?

**Hypothesis.** Every such expression has magnitude at most 253952.
All 36 previous width refusals should become 36-byte modules. A second
pass should return identical bytes and assigned fuel.

## Evidence and choice

- [W3C Core 2 draft, 2026-09-30, §5.2.2](https://www.w3.org/TR/2026/CRD-wasm-core-2-20260930/#integers)
  defines signed terminal bytes and the recursive radix-128 rule. Legal
  redundant sign extension contradicts treating every valid encoding as
  unique. Keep exact reserialization and explicitly reject padding.
- [LLVM 24.0.0git, encodeSLEB128, lines 24–47](https://llvm.org/doxygen/LEB128_8h_source.html#l00024)
  checks the sign bit against the arithmetic shift and can pad. Use the
  unpadded stopping rule in the independent oracle. Lean uses Euclidean
  division and remainder, with a separate signed terminal digit.

Widen only standalone literals. Allowing three-byte leaves within sums
would break closure. For example 1048575 + 1 needs four immediate bytes.
The original body, envelope, i32 checks and IntSum evaluation stay fixed.
Wide.lift tries the old parser then matches one exact additional frame.
Wide.run checks the bytes with the existing modular interpreter or reads
that three-byte payload. Whole-frame comparison also checks header and
length fields. This extends a local model, with no general engine proof.

## Universal results

In AxiomProofs.Recompile.Wasm.Wide, sum_bound follows by charging 2048
units of magnitude per body byte plus one extra byte per tree. A leaf
fits this charge, and the add opcode pays for combining two trees.
At 123 bytes the bound is 2048 × 124. A 31-leaf chain reaches it.

For each signed v in [−1048576,1048575], compare all modules yielding v
under Wide.run. The fixed overhead is 32 bytes. encode_size and
encode_minimum prove **U = L = 34** for [−64,63], **35** for the rest
of [−8192,8191] and **36** otherwise, gap zero. Every distinct competitor
needs at least 37 bytes. One proposal suffices.

recompile_complete requires permission, unobserved instruction timing
and successful source replay. No extra result range premise remains.
recompile_sound preserves the result and checks all VM boundary magnitudes,
stack capacity and fuel. For A adds the assigned VM fuel drops by 2A,
preserving spare fuel. Traps, failed checks and unsupported input refuse
replacement. retain_success preserves every earlier success and
recompile_idempotent proves exact replay of selected bytes and fuel.
The procedure uses decoded instructions directly. Materializing the
theorem's unary VM encodings can be expensive. No Wasm engine metering,
host time, memory, energy or area guarantee follows.

## Experiment

Lean 4.36.0 and Node v26.13.1. Repeat the 244 owned fixtures in
RecompileWasm.md with three slots, cap 20000 and three spare steps.
Check compiled code, actual VM outcome, monitored output and old decision.
Node independently assembles both modules and executes both exports.

| Cases | Input bytes | Output bytes |
| --- | ---: | ---: |
| 208 retained | 8643 | 7205 |
| 36 previously refused | 1496 | 1296 |
| All 244 | 10139 | 8501 |

All passed. Two additional 155-byte chains gave −253952 and 253921.
Eleven literal checks cover signed endpoints and width transitions.
A valid one-bit mutation of 8192 gives 8193 at the same size. The
source (8191 + 2) + −1 fails at cap 8192 and succeeds at 8193.
Four valid controls outside the subset and six malformed modules were
refused. Node executed the former and rejected the latter. These are
bounded checks. No speed comparison was made.

**Next.** Test independent admission of supplied final Wasm bytes with
reference fallback on wrong value, budget or peak. Keep the existing
review replay policy pinned until migration is explicitly modeled.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmWide
lake env lean -DwarningAsError=true tests/RecompileWasmWide.lean
set -o pipefail
lake env lean -DwarningAsError=true --run tests/RecompileWasmWide.lean | \
  node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWasmWide.md | sed '1d;$d')"
```

## Independent replay

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n').map(s => JSON.parse(s));
let index = 0, retained = 0, before = 0, after = 0, extra = 0;
const add = 0x6a;
function literal(n) {
  const ops = [0x41];
  for (;;) {
    const d = n & 127;
    n >>= 7;
    if (n === (d & 64 ? -1 : 0)) return [...ops, d];
    ops.push(d | 128);
  }
}
function verify(bytes, ops, expected) {
  const head = Buffer.from('0061736d010000000105016000017f03020100070501016600000a','hex');
  assert.deepEqual(bytes, [...head,ops.length+4,1,ops.length+2,0,...ops,11]);
  const m = new WebAssembly.Module(Uint8Array.from(bytes));
  assert.deepEqual(WebAssembly.Module.imports(m), []);
  assert.equal(new WebAssembly.Instance(m).exports.f(), expected);
}
function check(ops, v) {
  const [src,out,old] = rows[index++];
  verify(src,ops,v);
  verify(out,literal(v),v);
  assert.ok(out.length < src.length);
  assert.equal(old, literal(v).length < 4);
  if (old) retained++;
  else extra += src.length;
  before += src.length;
  after += out.length;
}
const chain = x => [...literal(x), ...Array(30).fill([...literal(x),add]).flat()];
check([...literal(5),...literal(-8),add,...literal(1),add],-2);
const points = [-8192,-129,-65,-64,-1,0,1,63,64,128,8191];
for (const a of points) for (const b of points) {
  const pair = [...literal(a), ...literal(b)];
  check([...pair,add,...literal(-1),add],a+b-1);
  check([...pair,...literal(-1),add,add],a+b-1);
}
check(chain(64),1984);
assert.equal(index,244);
assert.equal(retained,208);
for (const x of [-8192,8191]) {
  const [src,out] = rows[index++];
  verify(src,chain(x),31*x);
  verify(out,literal(31*x),31*x);
}
for (const v of [-1048576,-8193,-8192,-65,-64,63,64,8191,8192,8193,1048575])
  verify(rows[index++],literal(v),v);
for (const [ops,v] of [[[65,128,128,0],0],[[65,255,255,127],-1],
    [literal(1048576),1048576],[[...literal(8192),...literal(1),add],8193]])
  verify(rows[index++],ops,v);
for (let i=0;i<6;i++)
  assert.equal(WebAssembly.validate(Uint8Array.from(rows[index++])),false);
assert.equal(index,rows.length);
console.log({retained,before,after,extra,rows:index});
```
