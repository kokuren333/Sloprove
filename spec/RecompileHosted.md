# 2026-12-15 · Hosted rollback for a lifted exact layer

**Question.** Can a fresh hosted call stage the exact merged layer from
[the Neural experiment](RecompileNeural.md), then survive a late veto
without losing fuel accounting or publishing twice? Predict a tight
31-instruction reserve and examples where either artifact alone exceeds
the same intermediate magnitude cap.

## Evidence and choice

- [Specifying and Verifying the Correctness of Dynamic Software Updates](https://www.cs.cmu.edu/~smagill/papers/dsu-submission.pdf#page=1),
  abstract and §6, especially Figure 10. Checked the combined-program
  approach and the distinction between bounded counterexample search
  and verification of update properties. Compare old and new behavior
  under one application contract. Avoid in-flight state transformation
  by switching only at a fresh invocation.
- [EIP-140](https://eips.ethereum.org/EIPS/eip-140) (2017-02-06),
  Specification, separates discarded effects from remaining gas and
  allows rollback itself to fail. [EIP-8037](https://eips.ethereum.org/EIPS/eip-8037)
  (created 2025-10-01, Last Call draft), Gas accounting for halts and
  reverts, restores a separate state-gas baseline. Keep a snapshot but
  reject any refund for executed instructions. There is no state-gas
  currency here. Reserve the whole retry before starting. Restoring an
  immutable list pointer has no VM instructions in this model.

## Scope and proof

This pure Linux/Windows hosted model has one immutable integer input,
one owned twin v0 stream and one untrusted proposed job. Only
`dispatch` models the complete policy. The caller controls the flags.
No shared writers, preemption, external effects, secrets observable
through timing, or live replacement. A fixed positive denominator stays
outside the VM. Observable state is refusal or a journal with exactly
one new (numerator, spare fuel) pair. On refusal the caller keeps its
snapshot. Step observation forces reference execution. The private
receipt counts execution even on veto.

Require read and publish capabilities, at least five operand slots,
21+k reference fuel and 21 execution steps available. Reject before
dispatch on bad decoding, unsupported shape, trap, exhaustion or cap
failure. No raw VM error is converted to success. This interface
collapses errors to refusal and cannot serve clients requiring distinct
trap reports. An exact replacement requires independent permission to
replace and retry, hidden steps, 10+k fuel, equality to the full certified
rewrite, and a fresh successful check. Each bit list is screened at 257
bits before decoding at most 256. No proposal search.

`probe_sound` and `probe_complete` relate the monitor to actual
`exec` over all prefixes, including eager subtraction, boolean slots and
the final stack. `reference_sound` links publication to typed source
evaluation. `eligible_sound` gives all-input `runEncoded` equality,
with peak checks specific to the current input. `dispatch_sound`
covers every proposal, journal and veto. A failed offer runs only the
checked reference. A late veto drops the tentative journal and executes
the reference with the original input and fuel.

By `execution`, `rollback` and `minimum`, for each eligible pair the
least execution ceiling covering both veto outcomes has **L = U = 31,
gap 0**. Commit consumes 10 instructions and a late veto consumes
10 + 21. Reference alone consumes 21. This fixes the retry protocol.
Preflight additionally simulates 21 steps on a successful reference
and 10 more on a successful proposal. Thus counting simulated and
executed instructions gives 42 for checked reference alone, 41 for
commit and 62 for retry. Decoding, checks, journal storage, host memory,
wall time, energy and area remain outside the bound. No host speed claim.

## Reproduction and bounded results

Lean 4.36.0 and Node v26.13.1. The independent oracle constructs both
bit strings and predicts peaks algebraically for the grid below. Five
slots, 24/13 fuel, all capabilities enabled, hidden timing. The initial
JavaScript oracle produced negative zero for two negative products at
zero activation. Adding integer zero normalizes that representation.

All 6,480 dispatches matched, including 2,856 refusals, 2,466 reference
runs, 579 commits and 579 retries. Of 810 input/layer/cap combinations,
25 fit only the reference and 34 only the proposal. At t = x = 0,
a = b = 3 and cap 3, the merged constant 6 fails. At t = 0, x = 2,
a = 3, b = −2 and cap 5, the original product 6 forbids both paths
despite a final 2. Separate controls cover authority, observed timing,
wrong fuel, malformed streams, traps and accidental equality at zero.
Next bound Wasm reserialization work before further runtime integration.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileHosted
lake env lean -DwarningAsError=true tests/RecompileHosted.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileHosted.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileHosted.md | sed '1d;$d')"
```

## Independent replay

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows = readFileSync(0,"utf8").trim().split("\n").map(s=>JSON.parse(s))
const push = n => "0001"+Number(n<0)+"1".repeat(Math.abs(n))+"0"
const unit = (t,w) => "00110"+push(t)+"0111"+push(0)+"00110"+push(t)+"01011001"+push(w)+"0110"
const peak = (...xs) => Math.max(...xs.map(Math.abs))
let i=0, refused=0, fallback=0, committed=0, retried=0, refOnly=0, optOnly=0
for(const t of [-3,0,3]) for(const a of [-3,0,3]) for(const b of [-2,0,3]){
  const [T,A,B,ref,dst,actual]=rows[i++]
  assert.deepEqual([T,A,B],[t,a,b])
  assert.equal(ref.join(""),unit(t,a)+unit(t,b)+"0100")
  assert.equal(dst.join(""),unit(t,a+b))
  const expected=[]
  for(const x of [-3,-1,0,1,2,3]) for(const m of [3,5,6,12,36]){
    const h=Math.max(0,x-t), v=0+h*a+h*b
    const base=peak(x,t,x-t,a,b,h*a,h*b,v)<=m
    const trial=peak(x,t,x-t,a+b,h*(a+b))<=m
    if(base && !trial) refOnly++
    if(!base && trial) optOnly++
    for(const n of [20,21,30,31]) for(const veto of [false,true]){
      if(!base || n<21){refused++; expected.push(null); continue}
      let steps=21
      if(n<31 || !trial) fallback++
      else if(veto){retried++; steps=31}
      else {committed++; steps=10}
      expected.push([steps,[[v,3],[-7,2],[5,0]]])
    }
  }
  assert.deepEqual(actual,expected)
}
assert.equal(rows.length,i)
console.log({i,refused,fallback,committed,retried,refOnly,optOnly})
```
