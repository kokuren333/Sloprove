# 2026-12-15 · Checking supplied Wasm bytes and fuel

**Question.** Can a hosted caller select the minimum closed sum module
without calling the optimizer or trusting the supplied fuel?

**Hypothesis.** Under the Wide grammar, two successful replays with equal
signed result and spare VM fuel, a strict decrease and a 36-byte output
cap should identify exactly the smaller incumbent outputs when replacement
is permitted and instruction timing is unobserved. Merely comparing engine
results should allow some changes that violate the hosted contract.

## Primary evidence checked on 2026-12-15

- [CompCert Allocation, lines 1151–1185](https://compcert.org/doc/html/compcert.backend.Allocation.html#check_function)
  checks the output of an external allocator against its input, including
  stack size and signature checks at entry. Adopt the separation between
  proposal and validation. Closed deterministic sums can be replayed
  directly. Selection keeps the reference on failure instead of propagating
  a compilation error.
- [Wasmtime Store::set_fuel](https://docs.wasmtime.dev/api/wasmtime/struct.Store.html#method.set_fuel)
  documents zero charges for some operators and a trap on depletion.
  [WebAssembly 3.0 implementation limits, 2026-12-11](https://webassembly.github.io/spec/core/appendix/implementation.html#execution)
  allow engine-specific stack limits and errors. These rule out assuming
  that one VM step per instruction certifies portable engine budgets.
  Keep metering on the lifted AxiomVM side only. Neither external
  implementation supplies a proof here.

## Contract and universal results

At fresh entry, supply one reference and one proposal, each with complete
bytes and VM fuel. Use the unchanged subset in RecompileWasmWide.md.
The selector shares the existing canonical lift and VM replay, including
the lift's reserialization checks. It calls no proposal generator.
Inspect at most 37 proposal bytes for the cap. Compare full lengths only
after successful bounded lifts. Require permission and unobserved steps.
Both replays check stack capacity, every intermediate magnitude and fuel.
Two refusals cannot establish equivalence. On rejection retain the original
bytes **and** budget. A failed monitor still blocks execution.

In AxiomProofs.Recompile.Wasm.Wide, monitor_sound relates successful
replay to IntSum source evaluation, local Wasm execution, runEncoded and
all VM boundary checks. For A additions and k spare steps the supplied
fuel must be 2A + 1 + k. accepts_spec and accepts_iff prove the hypothesis.
Every distinct competitor to a canonical literal takes at least 37 bytes,
so a successful candidate needs exactly k + 1 fuel. select_preserves
covers arbitrary proposals and environments, including fallback on
malformed input or traps. select_recompile covers ties.

For any permitted, successful reference, fix the contract, result v and
spare k. Among **all** requests giving that monitor result, select_minimum
proves the generated and selected request uniquely minimizes module bytes.
U = L = 34 for −64…63, 35 for the rest of −8192…8191 and 36 otherwise
within the signed 21-bit domain. Gap zero. A bad proposal can leave
a larger reference in place. No live transition, general engine proof,
host validation cost bound, speed, memory, power or area result follows.
The earlier review policy remains unchanged.

## Bounded experiment

Lean 4.36.0 and Node v26.13.1. Compile (−100 + 75) + −50 and
(−100 + −50) + 75 and their sign reversals. Compare actual VM outcomes
at stack three and fuel eight, reconstruct the Wasm bytes independently
and execute the exports. Both negative results are −75. The peaks are
100 and 150. At cap 127, two slots and fuel eight, only the first can
use the 35-byte literal with fuel four. Each source takes 42 bytes.

Cross caps 99, 100, 127, 149, 150 with one to three slots, reference
fuel 4, 5, 8 and proposed fuel 0, 1, 3, 4, 5. All 900 decisions matched.
A result-only comparison accepts all 900. Replay refused 700 sources,
160 more proposals failed the budget comparison and 40 were selected.
Independent controls include a valid padded zero rejected by the lift,
a shorter equivalent 37-byte sum rejected as nonminimal, an 8192 → 8193
mutation of equal length, truncation and trailing data. Lean also tests
policy denial, step observation, bad lengths, oversized input and ties.

**Next.** Bound validation work in terms of decoded instructions and
stack inspections before using selection in a runtime. Keep host cost
separate from guest fuel.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmSelect
lake env lean -DwarningAsError=true tests/RecompileWasmSelect.lean
set -o pipefail
lake env lean -DwarningAsError=true --run tests/RecompileWasmSelect.lean | \
  node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWasmSelect.md | sed '1d;$d')"
```

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n').map(x => JSON.parse(x));
let i = 0, selected = 0, blocked = 0, mismatch = 0;
function verify(bytes, ops, v) {
  const prefix = Buffer.from('0061736d010000000105016000017f03020100070501016600000a','hex');
  assert.deepEqual(bytes,[...prefix,ops.length+4,1,ops.length+2,0,...ops,11]);
  const mod = new WebAssembly.Module(Uint8Array.from(bytes));
  assert.deepEqual(WebAssembly.Module.imports(mod),[]);
  assert.equal(new WebAssembly.Instance(mod).exports.f(),v);
}
const lit = v => v >= -64 && v < 64 ? [65,v&127] : [65,(v&127)|128,(v>>7)&127];
for (const s of [-1,1]) for (const high of [false,true]) {
  const [src,dst] = rows[i++];
  const [a,b,c] = (high ? [-100,-50,75] : [-100,75,-50]).map(x => x*s);
  const v = a+b+c;
  verify(src,[...lit(a),...lit(b),106,...lit(c),106],v);
  verify(dst,lit(v),v);
  assert.deepEqual([src.length,dst.length],[42,35]);
  const peak = Math.max(...[a,b,a+b,c,v].map(Math.abs));
  for (const cap of [99,100,127,149,150]) for (const slots of [1,2,3])
    for (const f of [4,5,8]) for (const g of [0,1,3,4,5]) {
      const ref = slots>=2 && peak<=cap && f>=5;
      const out = Math.abs(v)<=cap && g>=1;
      const ok = ref && out && f-5===g-1;
      assert.deepEqual(rows[i++],[ok,ref,out,ok ? g : f]);
      if (!ref) blocked++;
      else if (!ok) mismatch++;
      else selected++;
    }
}
for (const [ops,v] of [
  [[65,1,65,127,106,65,0,106],0],[[65,0],0],[[65,0,65,0,106],0],
  [[65,128,0],0],[[65,255,63,65,1,106],8192],[[65,128,192,0],8192],
  [[65,129,192,0],8193]]) verify(rows[i++],ops,v);
for (let j=0;j<2;j++) assert.equal(WebAssembly.validate(Uint8Array.from(rows[i++])),false);
assert.equal(i,rows.length);
assert.deepEqual([selected,blocked,mismatch],[40,700,160]);
console.log({selected,blocked,mismatch});
```
