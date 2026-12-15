# 2026-12-15 · Recompiling a signed threshold mask

**Question.** Can we recover the same typed conditional from an owned
AxiomVM bitstream and a unary Wasm module, eliminate its Wasm branch,
and give a concrete input when two supported artifacts disagree?

**Hypothesis.** Returning the signed comparison saves eight bytes for
every one-digit cutoff. Testing only the two extreme i32 inputs misses
every adjacent cutoff mismatch. The lesser cutoff always exposes it.

## Evidence and design

Checked on 2026-12-15. No external code was run.

- The WebAssembly reference [encoder](https://raw.githubusercontent.com/WebAssembly/spec/main/interpreter/binary/encode.ml)
  maps signed i32 less-than to 0x48. The [interpreter](https://raw.githubusercontent.com/WebAssembly/spec/main/interpreter/exec/eval.ml)
  handles Compare with ordered operands and a Boolean result, and
  dispatches If on an i32. The [integer tests](https://raw.githubusercontent.com/WebAssembly/spec/main/test/core/i32.wast)
  check equality and negative inputs including INT_MIN. Use signed order,
  test equality explicitly and reject the unsigned opcode.
- Binaryen [OptimizeInstructions.cpp](https://raw.githubusercontent.com/WebAssembly/binaryen/main/src/passes/OptimizeInstructions.cpp)
  lines 3489–3496 normalizes a select condition with two eqz operations
  when it cannot establish Boolean output. Specialize the principle to
  structured if with pure constant arms. Skip normalization only because
  lt_s returns exactly zero or one. Returning an arbitrary nonzero
  condition would fail for 2.
- [ISSTA 2026 experience paper](https://conf.researchr.org/details/issta-2026/issta-2026-research-papers/85/Finding-and-Understanding-Missed-Optimizations-in-WebAssembly-Optimizer-Experience-P)
  abstract reports missed optimizations associated with wasm-opt's tree
  representation. We compare final artifacts directly. No inference
  about whether any version misses this rule.

## Contract and proofs

`Recompile.Mask.source` is the typed specification for one sample x.
Return integer 1 below cutoff k, otherwise 0. Allow k from −64 through
63 and signed i32 x. No arithmetic overflow or observable effects.
This is offline compilation of owned fixtures at fresh entry. No timing,
step trace, host replacement or recovery claim.

The VM uses its existing eager select. Both arms are total constants.
Its Boolean comparison alone would return the wrong type. Keep the
compiled code, one integer slot in the environment, empty initial stack,
at least three operand slots and six fuel plus arbitrary spare.
`exec_code` preserves that spare. `bits_length` gives 32 + |k| bits.
Two slots overflow and five fuel at three slots exhausts. Untyped
or missing inputs can trap. No VM budget is converted to engine fuel.

Wasm exports only f(i32) → i32. After local.get 0, i32.const k and
i32.lt_s, either return directly or use if (result i32) with constants
1 and 0. Operand peak is two by inspection. Exact reserialization and
VM decoding bound accepted inputs to 46 bytes and 96 bits respectively.
`run_emit` proves local execution including refusal outside signed i32.
`check_sound` relates supplied bytes to runEncoded for every eligible
budget, or certifies disagreement at the returned sample. Unknown
artifacts give no verdict. `minimum` proves the direct 38-byte module
uniquely minimizes complete bytes for each mask among both admitted
forms at all 128 cutoffs. General Wasm, engine correctness, latency,
memory and energy remain open.

## Bounded results

Node v26.13.1 rebuilt both encodings independently and compared actual
engine calls and Lean results with bit 32 of the exact BigInt difference.
All 33,280 pairs agreed across all cutoffs, all signed bytes and four
i32 boundary inputs. There were 16,576 ones. Total Wasm size fell from
5,888 to 4,864 bytes. Both extreme inputs missed all 128 cyclic neighbor
mismatches. Every returned witness reproduced. Lean refused seven bad
VM streams and ten Wasm controls. Node rejected seven malformed modules
and accepted unsigned comparison, swapped arms and padded zero. The
first two were wrong at −1 for cutoff zero. Padded zero was equivalent
but outside the canonical grammar.

Switch to held-out offline harness evaluation. Reuse these boundary and
refusal cases as quality checks before considering compact replay.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileMask
lake env lean -DwarningAsError=true tests/RecompileMask.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileMask.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileMask.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const rows = readFileSync(0,'utf8').trim().split('\n').map(JSON.parse)
const negative = rows.pop()
assert.equal(rows.length,128)
const xs = [-2147483648,-2147483647,...Array.from({length:256},(_,i)=>i-128),
  2147483646,2147483647]
const header = Buffer.from('0061736d0100000001060160017f017f03020100070501016600000a','hex')
function moduleBytes(k,branch) {
  const ops = [32,0,65,k&127,72]
  if (branch) ops.push(4,127,65,1,5,65,0,11)
  const body = [0,...ops,11]
  return [...header,body.length+2,1,body.length,...body]
}
function instantiate(bytes) {
  return new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(bytes))).exports.f
}
const oracle = (x,k) => Number(((BigInt(x)-BigInt(k)) >> 32n) & 1n)
let before=0, after=0, cases=0, ones=0, missed=0
const functions = rows.map(([k,bits,b,dst,values],i) => {
  assert.equal(k,i-64)
  const vm = '00110'+'0001'+Number(k<0)+'1'.repeat(Math.abs(k))+'0'+
    '0111'+'0001010'+'000100'+'1001'
  assert.equal(bits.join(''),vm)
  assert.deepEqual(b,moduleBytes(k,true))
  assert.deepEqual(dst,moduleBytes(k,false))
  const f = instantiate(b), g = instantiate(dst)
  assert.equal(values.length,xs.length)
  xs.forEach((x,j)=>{
    const y = oracle(x,k)
    assert.equal(values[j],y)
    assert.equal(f(x),y)
    assert.equal(g(x),y)
    ones+=y
    cases++
  })
  before+=b.length
  after+=dst.length
  return g
})
rows.forEach(([k,,,,values,w],i)=>{
  const j=(i+1)%128, g=functions[j]
  assert.equal(w,Math.min(k,j-64))
  assert.notEqual(values[xs.indexOf(w)],g(w))
  if ([0,xs.length-1].every(t=>values[t]===g(xs[t]))) missed++
})
assert.equal(missed,128)
assert.equal(negative.length,10)
negative.forEach((b,i)=>{
  assert.equal(WebAssembly.validate(Uint8Array.from(b)),i<3)
  if (i<3) assert.equal(instantiate(b)(-1),i===2?1:0)
})
console.log({cases,ones,before,after,missed,validOutside:3,malformed:7})
```
