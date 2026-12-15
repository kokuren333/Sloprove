# 2026-12-15 · Bounding Wasm lifting before VM replay

**Question.** How many literals must a postfix reader permit to preserve
every lift of a closed sum? Can it skip repeated signed-range evaluations
and still reject every previously refused byte list?

**Hypothesis.** A quota of 41 pushes is sufficient and necessary.
The resulting parser constructs at most 81 sum nodes even on malformed
prefixes. A quota of 40 should reject a valid 155-byte reference.

## Evidence and choice

- [WebAssembly 3.0, binary values, 2026-12-11](https://webassembly.github.io/spec/core/binary/values.html#integers)
  specifies signed terminals, continuation digits and permitted redundant
  sign extension. Use the signed digit ranges. Keep the full frame
  comparison because decoding alone would accept padded 24.
- [wasmparser 0.264.0, OperatorsReader](https://docs.rs/wasmparser/latest/wasmparser/struct.OperatorsReader.html)
  checked read, visit_operator and finish on 2026-12-15. This incremental
  interface separates malformed reads and trailing input checks. Use
  local checks and exact exhaustion. An end check alone cannot establish
  the envelope, stack or canonical spelling. A general visitor and its
  control stack are unnecessary for this grammar.

## Universal results

Scan.read limits pushes across the whole parse. Reducing two trees
keeps their total leaf count. read_iff characterizes success with any
incoming forest and quota. A complete narrow tree with n leaves needs
at least 3n − 1 instruction bytes in the 123-byte body. quota_iff gives
L = U = 41 for the minimum uniform quota over all old narrow lifts.
Forty additions of zeros witness necessity.

Charge a node for each decoded push or successful reduction, retaining
charges even on refusal. Each consumes one unit of twice the remaining
quota plus stack length. A nonempty forest retains at least one unit.
read_bound and read_exact account for arbitrary initial stacks. A wide
standalone success costs one since both continuation bits stop the narrow
read before a push. lift_bound and lift_tight give L = U = 81 for the
worst charge of this fixed algorithm over every byte list. Both gaps are
zero. No exhaustive search or optimality across different algorithms.

Every narrow literal has magnitude at most 8192. fits_of_literals bounds
each subtree by 8192 times its leaves, at most 335872. This makes the
old recursive fits test redundant here, even before canonicality checks.
The tighter previous bound after acceptance still applies. parse_eq and
lift_eq recover exactly the same typed trees and refusals. recompile_eq
uses the depth-counted replay proof and preserves full output bytes and
fuel, including rejection on intermediate peaks, stack failure, denied
permission or observable steps. Fresh entry only. Parser quotas never
supply VM fuel. Keep selection and review unchanged.

## Reproduction

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmScan
lake env lean -DwarningAsError=true tests/RecompileWasmScan.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileWasmScan.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWasmScan.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n').map(s => JSON.parse(s));
const hdr = [...Buffer.from('0061736d010000000105016000017f03020100070501016600000a','hex')];
const frame = a => [...hdr,a.length+4,1,a.length+2,0,...a,11];
const pushes = n => Array(n).fill([65,127]).flat();
const adds = k => Array(k).fill(106);
function run(bytes) {
  const b = Uint8Array.from(bytes);
  if (!WebAssembly.validate(b)) return null;
  return new WebAssembly.Instance(new WebAssembly.Module(b)).exports.f();
}
let i=0, base=0, capped=0, fewer=0, accepted=0;
function check(b,cost,v=null,dst=[]) {
  const row=rows[i++];
  assert.deepEqual(row,[b,cost,dst,dst.length ? 85-cost : 0]);
  assert.equal(run(row[0]),v);
  if (dst.length) {
    assert.equal(run(row[2]),v);
    accepted++;
  }
}
for(let n=0;n<=61;n++) for(let k=0;k<=n+1 && 2*n+k<=123;k++) {
  const b=frame([...pushes(n),...adds(k)]);
  const before=n+Math.min(k,Math.max(n-1,0));
  const after=n>41 ? 41 : before;
  base+=before; capped+=after; fewer+=Number(after<before);
  if (n===k+1) check(b,after,-n,frame([65,128-n]));
  else check(b,after);
}
const full=frame([65,192,0,...pushes(40),...adds(40)]);
const front=full.slice(0,31), wide=frame([65,128,192,0]);
check(full,81,24,frame([65,24]));
check(wide,1,8192,wide);
check([...front,...pushes(42),...adds(40)],41);
check([...front,...pushes(62)],41);
check(full.slice(0,-1),81);
check([...full,0],0);
check(full.with(29,124),81);
check(full.with(0,1),81);
check(frame([65,152,0]),1,24);
check(frame([65,128,192,0,65,1,106]),0,8193);
check([...front,65],0);
check([...front,65,128],0);
check(frame([65,128,128,128]),0);
assert.equal(i,rows.length);
console.log({i,accepted,base,capped,fewer});
```

## Experiment and limits

Lean 4.36.0 and Node v26.13.1. The baseline uses the same instrumented
reader with quota 62. Only 124 bytes remain after dropping 31, so the
two-byte minimum per push makes this quota nonbinding. read_bytes uses
twice the remaining bytes plus stack length, decreasing by at least three
per node. baseline_bound and baseline_tight give U = L = 82 on inputs
up to 155 bytes. With 42 pushes then 40 adds and no end, the charge drops
from 82 to 41. A missing end after a complete 81-node tree still costs 81.
These bounds count tree construction, excluding header work, comparisons,
list copying, lowering and replay. No latency, allocation, energy or area
result follows.

For n = 0…61 copies of −1 followed by k = 0…n+1 adds with 2n+k ≤ 123,
compare the 62-quota read with readBody and both recompilers with an
independent byte and arithmetic oracle. The 1,364 cases cost 64,412 versus
55,802 nodes. Charges fell in 420 cases, all refusals. The 41 accepted
chains tie on construction. As a separate source-level cost, recursively
evaluating both children at each add in fits on a 41-leaf chain requires
1 + … + 40 = 820 sum additions including the parent additions. The new
narrow frame check requires zero such additions. This excludes arithmetic
on lengths and immediates and is not a measurement of compiled code.

Thirteen further cases include a full 155-byte sum returning 24, wide
8192, malformed lengths, bad magic, truncations, trailing bytes, 62
pushes without end, padded 24 and a wide operand inside a sum. Node
executes those last two despite local refusal. Across 1,377 inputs the
engine accepted 45, including all 43 local successes. Lean checked source
compilation against lowering, runEncoded, output fuel and idempotence.
Node reconstructed and executed every accepted input and output. The
full sum passes with 41 slots and 81 steps but fails with 40 slots, 80
steps, cap 63, missing permission or step observation. Tests grant no
engine correctness guarantee.

**Next.** Bound list copying during reserialization and compare an
accumulator printer with the existing append-based body on both tree
associations. Preserve exact rejection and output bytes.
