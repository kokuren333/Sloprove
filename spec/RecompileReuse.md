# 2026-12-15 · Reusing a hosted preflight decision

**Question.** Can repeated exact Neural calls skip the entire
[preflight](RecompilePreflight.md) and still match fresh hosted dispatch
under a changed journal, late veto or stale request? Predict savings of
21 decoder attempts and 31 simulated steps on every hit, and at least
one false authorization if equality of the two jobs alone suffices.

## Evidence and decision

Checked on 2026-12-15.

- [Verified Memoization and Dynamic Programming, §2.3](https://home.in.tum.de/~wimmers/papers/Memoization_DP.pdf#page=5)
  defines consistency by relating each stored result to the pure function
  at its key. Use a Lean proof field for exactly that relation. Keep a
  single decision for a successful rewrite. Caching the whole receipt
  would also need the journal and veto and would skip required execution.
- [Bazel 10.0.0-pre.20260908.2, 2026-09-15](https://bazel.googlesource.com/bazel/%2B/refs/heads/release-10.0.0-pre.20260916.7rc1/CHANGELOG.md)
  records invalidation on remote endpoint and instance changes. This
  illustrates why a matching artifact can still have stale context.
  Include the entire policy and input even when a change would be
  harmless. No hash, shared storage, external proof import or reuse
  across interpreter versions.

## Contract and bounds

One private slot in the pure [hosted model](RecompileHosted.md). Check
read and publish rights before equality. Compare the input, both full
v0 bit lists, both fuel values and all eight policy fields. Missing or
mismatched entries run fresh validation once. Only a checked replacement
fills the slot. Refusal or reference fallback clears it. A veto discards
the tentative journal and reruns the reference. It does not invalidate
the pure eligibility proof. A persistent revocation must change policy
or discard the slot. No mutable writers, host deployment, observable
timing, secret inputs or in-flight code changes.

`entry_spec` establishes current reference and replacement eligibility
for every entry. This includes both intermediate peak checks, five slots,
21+k and 10+k fuel and a reserve of 31 execution steps. The contract
rejects trapped or exhausted references. Step observation forces the
reference on admitted calls. `run_eq` covers every slot, input, policy,
bitstream pair, journal and veto. It preserves refusal or the whole
receipt, including numerator, spare fuel and execution charge. `warm`
gives 10 executed instructions on commit and 31 on veto.

`payload_iff` proves the least uniform ceiling on the two stored
artifact lengths is **458 bits**. Source length is at most 256 and the
replacement saves at least 54. Threshold zero, weights 76 and 76,
input zero and cap 152 attain 256 + 202. This bounds encoded payloads
only. Integers, proof erasure, list representation, equality, allocation,
total memory, wall time, energy and area have no cost guarantee here.

## Bounded results

Lean 4.36.0 and Node v26.13.1. Compile four typed twins, lift and
recompile their actual bits. Each stream starts empty. For each of 18
changes run base twice, variant twice, base once. Veto the second call
of each pair. Supply a different journal every time. Node reconstructs
both encodings, predicts the first excessive intermediate and checks
each receipt, hit, occupancy and both counters against the scripted
sequence. All 360 matched, including 58 refusals, 68 fallbacks,
153 commits and 81 retries. Tests include equal sums with different
weights, changed fuel, truncation, 257-bit inputs and revoked rights.

A jobs-only key would authorize replacement incorrectly on 34 of 36
first changes to input or policy. For weights 3 and −2 at input 2,
lowering the cap from 6 to 5 still permits the final 2 but forbids the
reference product 6. At input zero with weights 3 and 3 the same change
permits the reference and forbids the merged literal 6.

149 hits reduced decoder attempts from 6,720 to 3,591 and simulations
from 8,862 to 4,243. Both paths executed 5,469 instructions, including
1,701 on veto retries after tentative work. In an equal-weight
simulation-plus-execution proxy, cold replacement costs 41 plus 21
per veto versus 42 for a freshly checked reference. Over n eligible
calls, h hits and v vetoes, strict improvement requires
`21*v < n + 31*h`. This excludes lookup and lifecycle costs. Keep the
incumbent until whole-call measurements justify adoption. Next rotate
to a practical portable branching example with final-byte replay.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileReuse
lake env lean -DwarningAsError=true tests/RecompileReuse.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileReuse.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileReuse.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows=readFileSync(0,"utf8").trim().split("\n").map(s=>JSON.parse(s))
const fixtures=[[0,3,-2,2,6],[0,3,3,0,6],[-1,2,1,1,6],[0,76,76,0,152]]
const push=n=>"0001"+Number(n<0)+"1".repeat(Math.abs(n))+"0"
const unit=(t,w)=>"00110"+push(t)+"0111"+push(0)+"00110"+push(t)+"01011001"+push(w)+"0110"
let calls=0,hits=0,refused=0,kept=0,commit=0,retry=0,execution=0
let fullD=0,fullS=0,usedD=0,usedS=0,blind=0,wrong=0
assert.equal(rows.length,fixtures.length)
for(const [i,[t,a,b,x,cap,j,p,actual]] of rows.entries()){
  assert.deepEqual([t,a,b,x,cap],fixtures[i])
  assert.equal(j.join(""),unit(t,a)+unit(t,b)+"0100")
  assert.equal(p.join(""),unit(t,a+b))
  const variants=["input","cap","slots","allowance","read","publish","replace","retry",
    "steps","fuel","dstFuel","cut","dstCut","long","dstLong","weights","wrong","spare"]
  let resident=null,index=0
  for(const change of variants) for(const [key,veto] of [
    ["base",false],["base",true],[change,false],[change,true],["base",false]]){
    const hit=resident===key
    const u=x+Number(key==="input"), limit=cap-Number(key==="cap")
    const A=a+Number(key==="weights"), B=b-Number(key==="weights")
    const h=Math.max(0,u-t), v=0+h*A+h*B
    const block=w=>[u,t,0,0,u,t,u-t,h,w,h*w]
    const fail=xs=>xs.findIndex(y=>Math.abs(y)>limit)+1
    const src=fail([...block(A),...block(B),v]), dst=fail(block(A+B))
    const denied=["read","publish","slots","fuel","long"].includes(key) || Math.abs(u)>limit
    const fallback=["allowance","replace","retry","steps","dstFuel","dstCut","dstLong","wrong"].includes(key)
    const d=denied?0:21
    const s=denied || key==="cut"?0:src || 21+(fallback?0:dst || 10)
    const spent=denied || key==="cut" || src?0:fallback || dst?21:veto?31:10
    // First changed call follows an eligible base with identical jobs here.
    if(!veto && variants.slice(0,9).includes(key)){
      blind++
      if(spent!==10) wrong++
    }
    resident=spent===31 || spent===10?key:null
    const counts=[d,s,hit?0:d,hit?0:s,+hit,+(resident!==null)]
    const out=spent?[spent,[[v,3+Number(key==="spare")],[index,7]]]:null
    assert.deepEqual(actual[index++],[counts,out],key)
    calls++; hits+=hit; execution+=spent
    fullD+=d; fullS+=s; usedD+=counts[2]; usedS+=counts[3]
    if(!spent) refused++
    else if(spent===21) kept++
    else if(veto) retry++
    else commit++
  }
  assert.equal(index,actual.length)
}
assert.equal(fullD-usedD,21*hits)
assert.equal(fullS-usedS,31*hits)
console.log({calls,hits,refused,kept,commit,retry,execution,fullD,fullS,usedD,usedS,blind,wrong})
```
