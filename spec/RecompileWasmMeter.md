# 2026-12-15 · Bounding magnitude checks during Wasm selection

**Question.** Can a hosted caller avoid scanning the entire operand stack
on every step, including when deciding to reject a proposed replacement?

**Hypothesis.** On fresh entry the magnitude of each new value needs
checking only once. The Wide selector should make the same decisions with
at most 82 magnitude comparisons for a reference and proposal together.
Changing association should affect full scans even when bytes have the
same length and the result and fuel are identical.

## Evidence and design

- [WebAssembly 3.0 validation algorithm, 2026-12-11](https://webassembly.github.io/spec/core/appendix/algorithm.html#validation-of-opcode-sequences)
  handles i32.add with two typed pops and one push. Adopt this local
  reasoning about the untouched suffix. Static type validation alone
  says nothing about runtime magnitude. Prove the property on actual VM
  steps and restrict it to pushInt and add.
- [Wastrumentation, ECOOP 2025, §4.5 and Fig. 7](https://doi.org/10.4230/LIPIcs.ECOOP.2025.23)
  separates loading, validation and execution and reports varying overhead
  and incomplete runs. Avoid injecting probes into the Wasm artifact.
  Measure only hosted replay checks. Guest fuel, byte size and host time
  can move independently.

## Proof and limits

Use the original lift, permission, step visibility and proposal cap.
Meter.inspect starts with an empty depth-counted stack. The existing
stepD_agree theorem covers traps and maintains the depth invariant.
After each successful step the new head is checked before proceeding.
Every other surviving value was already checked. A failed magnitude
test charges one, a trapping step charges zero. Exhausting fuel after
a push can now still incur a check where the old replay would stop.
For 1 + 1 at fuel one the counts rise from zero to one. Both return
refusal. Values can be constructed before rejection. This
is no host allocation limit.

Meter.loop_eq assumes the incoming stack has valid depth and range.
Never use the internal loop to admit an unchecked saved stack.
inspect_eq and choose_eq have no such premise. They establish equality
with monitor and select for all budgets and bytes, retaining fallback,
spare fuel, peak refusals and the previous minimum-size result. Review
replay and the original selector remain unchanged.

For A adds, at least 3A + 2 body bytes are needed in the narrow grammar.
The 123-byte cap gives at most 81 lowered instructions. A wide standalone
literal or any successful lift under the 36-byte proposal cap gives one.
A successful replay charges 2A + 1, and failure charges at most the
smaller of input fuel and lowered length. For the fixed Meter.choose
algorithm over all contracts and request pairs, choose_bound proves
U = 82 and choose_tight proves L = 82 for the smallest uniform ceiling.
The witness uses 41 zeros, left associated, with two slots and fuel 81,
and one proposed zero with fuel one. Gap zero for this worst case.
Better algorithms remain possible. No bound here on parser work for
invalid bytes, reserialization, lowering, arithmetic cost, time, memory,
energy or area.

## Reproduction

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmMeter
lake env lean -DwarningAsError=true tests/RecompileWasmMeter.lean
set -o pipefail
lake env lean -DwarningAsError=true --run tests/RecompileWasmMeter.lean | \
  node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWasmMeter.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n').map(s => JSON.parse(s));
let i=0, before=0, after=0;
const lit = v => [65,v&127];
function verify(bytes,ops,v) {
  const hdr = Buffer.from('0061736d010000000105016000017f03020100070501016600000a','hex');
  assert.deepEqual(bytes,[...hdr,ops.length+4,1,ops.length+2,0,...ops,11]);
  const mod = new WebAssembly.Module(Uint8Array.from(bytes));
  assert.equal(new WebAssembly.Instance(mod).exports.f(),v);
}
for (const v of [-1,1]) for (const right of [false,true]) {
  let ops=lit(v);
  for (let n=1;n<=41;n++) {
    const [src,dst,b,a]=rows[i++];
    verify(src,ops,n*v);
    verify(dst,lit(n*v),n*v);
    assert.deepEqual([b,a],[right ? n*n+1 : 3*n-1,2*n]);
    before+=b;
    after+=a;
    ops=right ? [...lit(v),...ops,106] : [...ops,...lit(v),106];
  }
}
const neg = Array(40).fill(lit(-1)).flat();
verify(rows[i++],[65,192,0,...neg,...Array(40).fill(106)],24);
verify(rows[i++],lit(24),24);
assert(!WebAssembly.validate(Uint8Array.from(rows[i++])));
verify(rows[i++],[65,1,65,1,106,65,127,106],1);
verify(rows[i++],lit(1),1);
verify(rows[i++],[65,130,0],2);
assert(!WebAssembly.validate(Uint8Array.from(rows[i++])));
assert.deepEqual([i,before,after],[rows.length,52808,6888]);
console.log({i,before,after});
```

## Bounded result

Lean 4.36.0 and Node v26.13.1. Compile 1…41 copies of +1 or −1 in each
association at exact fuel, stack and magnitude limits 41. Compare source
compilation with lowering, runEncoded with the arithmetic oracle, and both
selectors with the generated literal. Node reconstructs complete modules
and executes both exports. All 164 pairs matched. For successful runs
the baseline sums pre-step stack lengths from VM execution and adds
the final singleton test. Including the proposal, left and right chains
take 3n − 1 and n² + 1 respectively, versus 2n for both metered runs.
Totals were 52,808 and 6,888 magnitude checks. Singletons tie. These
are counts, with no time or deployment claim.

Seven more engine checks cover a 155-byte source and its result 24,
trailing data, cancellation through 2 and its result 1, padded 2
(valid in the engine, refused here) and stack underflow. At cap one,
(1 + 1) + −1 fails on check three even with just three fuel. Additional
Lean controls cover stack failure, denied policy, observed steps,
incorrect proposals and the 8192 wide result.

**Next.** Bound parser work on malformed prefixes separately from
successful lowering. Compare repeated tree evaluation during canonical
reserialization with a single traversal before changing the incumbent.
