# 2026-12-15 · Lifting and shrinking closed Wasm sums

**Question.** Can a complete, owned WebAssembly module be lifted into the
same IntSum as a VM stream, folded under the VM entry contract and emitted
at minimum byte length within a precisely delimited format?

**Hypothesis.** With one fixed function envelope, canonical constants and
addition only, every signed 14-bit result costs 34 or 35 bytes at minimum.
A byte-exact round trip should exclude some valid Wasm. A smaller output
can still be inadmissible under the source peak limit.

## Evidence and decision

- [WebAssembly Core 1.0](https://www.w3.org/TR/wasm-core-1/)
  (2019), §§4.3, 5.2, 5.4 and 5.5. Checked modular addition, signed
  LEB128 including permitted padding, opcodes 0x41 and 0x6a, expression
  termination and section lengths. Use signed representatives for the
  residue modulo 2³² and check each sum before identifying it with an
  unbounded integer. Require minimal encodings to preserve bytes on lift.
  Accepting padded forms while printing minimally would violate that law.
- [WasmCert-Coq](https://github.com/WasmCert/WasmCert-Coq#binary-parser-experimental)
  (README checked 2026-12-15) distinguishes its experimental binary parser
  from the mechanized semantics. Its [release history](https://github.com/WasmCert/WasmCert-Coq/releases)
  also records a printer bug affecting reinterpret opcodes. Those opcodes
  are outside our scope. This is a reason to test final bytes independently
  of the emitter. We use a restricted Lean reader and engine replay instead
  of assuming a general parser correct. No external code was imported.

## Contract and proof

One function f takes no arguments and returns i32. The envelope fixes
the magic, version, type, function and export sections, code section,
zero locals and final end. No memory, effects, custom sections, imports or
other instructions. Each leaf is in [−8192,8191]. Every internal sum must
fit signed i32. At most 123 instruction bytes keep both lengths within
one unsigned LEB byte. Lift examines at most 156 list elements before
the size decision. It reads the postfix body and checks exact whole-module
reserialization. The same reader instantiated with modular addition runs
the bytes after acceptance. The authoritative value is IntSum.source.eval.

In AxiomProofs.Recompile.Wasm, lift_emit and emit_lift prove both
directions. run_emit proves signed execution for every emitted tree.
recompile_sound links each success to actual runEncoded, optimizeAll and
checkedSum on the corresponding v0 encodings for any environment. It
checks permission, unobserved step timing, stack capacity, fuel and every
VM stack magnitude before replacing. For A additions and k spare steps,
source fuel is 2A + 1 + k and output fuel is 1 + k. These are VM budgets.
Wasm has no such meter here. Exhaustion, traps, unsupported bytes, a failed
policy or an unrepresentable folded result return none. This grants no
permission to execute either artifact. recompile_emitted covers acceptance.

For each fixed result v in [−8192,8191], compare every byte list whose
restricted run returns v. The single proposal has 32 envelope bytes and
two instruction bytes for −64 through 63, three otherwise. Every distinct
competitor needs two constants and addition, hence at least 37 bytes.
literal_feasible, literal_size and literal_minimum give **L = U = 34 or
35 bytes, gap zero**. This proof covers the local model. Correspondence
to standard Wasm and engine correctness remain external assumptions.
No latency, memory, energy, area or general Wasm minimum is inferred.

## Reproduction

Lean 4.36.0 and Node v26.13.1, from the repository root.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasm
lake env lean -DwarningAsError=true tests/RecompileWasm.lean
set -o pipefail
lake env lean -DwarningAsError=true --run tests/RecompileWasm.lean | \
  node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWasm.md | sed '1d;$d')"
```

The baseline (5 + −8) + 1 went from 40 to 34 Wasm bytes and from
eight to four assigned VM steps, returning −2. Also tested both
associations of a + b + (−1) for a,b in
{−8192,−129,−65,−64,−1,0,1,63,64,128,8191} and a 155-byte sum of
31 copies of 64. Three slots, magnitude 20000 and three spare steps.
Lean compared compilation, lift, VM execution and byte execution. Node
independently assembled the expected modules, compared every byte before
instantiation and checked f against arithmetic. All 244 sources passed.
The 208 eligible pairs totaled 8643 input and 7205 output bytes, counting
every fixture. The other 36 results required wider literals.

Lean refused an instruction body of 124 bytes. Node rejected eight invalid
controls and executed three that Lean deliberately refused, including
padded zero, 8192 and subtraction. At cap 63, (63 + 1) + −1 fails on 64.
The right association succeeds with three slots and fails with two.

**Next.** Retain the reference on independently authorized cases and
extend the constant codec to three bytes. Use the 36 refusals as a
baseline. Recheck the length threshold and signed boundaries before
widening the cost claim.

## Independent replay test

The command above reads this local JavaScript block. No binary files are written.

```js
// Compare every byte with independently assembled owned fixtures before execution.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const rows = readFileSync(0, 'utf8').trim().split('\n').map(line => JSON.parse(line));
let index = 0, replaced = 0, sourceBytes = 0, targetBytes = 0;

function constant(n) {
  const bytes = [0x41];
  for (;;) {
    const low = n & 0x7f;
    n >>= 7;
    if (n === (low & 0x40 ? -1 : 0)) return [...bytes, low];
    bytes.push(low | 0x80);
  }
}

function frame(ops) {
  const body = [0, ...ops, 0x0b];
  const code = [1, body.length, ...body];
  assert.ok(code.length < 128);
  return [0, ...Buffer.from('asm'), 1,0,0,0, 1,5,1,0x60,0,1,0x7f,
    3,2,1,0, 7,5,1,1,'f'.charCodeAt(0),0,0, 10,code.length, ...code];
}

function execute(actual, oracle, expected) {
  assert.deepEqual(actual, oracle);
  const module = new WebAssembly.Module(Uint8Array.from(actual));
  assert.deepEqual(WebAssembly.Module.imports(module), []);
  assert.equal(new WebAssembly.Instance(module).exports.f(), expected);
}

function check(ops, value) {
  const [src, out] = rows[index++];
  execute(src, frame(ops), value);
  if (value < -8192 || value > 8191) {
    assert.equal(out, null);
    return;
  }
  execute(out, frame(constant(value)), value);
  assert.ok(src.length > out.length);
  replaced++;
  sourceBytes += src.length;
  targetBytes += out.length;
}

const add = 0x6a;
check([...constant(5), ...constant(-8), add, ...constant(1), add], -2);
const values = [-8192,-129,-65,-64,-1,0,1,63,64,128,8191];
for (const a of values) for (const b of values) {
  const ab = [...constant(a), ...constant(b)];
  check([...ab, add, ...constant(-1), add], a + b - 1);
  check([...ab, ...constant(-1), add, add], a + b - 1);
}
const chain = constant(64);
for (let i = 1; i < 31; ++i) chain.push(...constant(64), add);
check(chain, 31 * 64);
const sources = index;

// Valid Wasm, including an operation outside the accepted alphabet.
for (const [ops, value] of [[[65,128,0], 0], [constant(8192), 8192], [[65,5,65,3,107], 2]]) {
  const [src, out] = rows[index++];
  assert.equal(out, null);
  execute(src, frame(ops), value);
}
for (let i = 0; i < 8; ++i) {
  const [src, out] = rows[index++];
  assert.equal(out, null);
  assert.equal(WebAssembly.validate(Uint8Array.from(src)), false);
}
assert.equal(index, rows.length);
console.log({sources, replaced, refused: sources - replaced, sourceBytes, targetBytes,
  validOutsideSubset: 3, invalid: 8});
```
