# 2026-12-15 · Single-decode hosted admission

**Question.** Can we preserve every [hosted](RecompileHosted.md)
receipt and refusal while decoding at most 21 instructions, even on a
malformed reference or late veto? Predict at most 31 simulated steps
separately and fewer decoder calls on the fixed replay grid.

## Prior work and decision

Checked on 2026-12-15.

- [EverParse, 2019, abstract and §1](https://www.microsoft.com/en-us/research/uploads/prod/2019/05/20190601everparse.pdf#page=1)
  verifies parser/serializer inverses and unique representations.
  Use both directions of the existing v0 canonicality proofs to replace
  repeated parsing with checked reconstruction. A suggested triple
  alone says nothing about the remaining instructions.
- [Vest, USENIX Security 2025, abstract](https://www.usenix.org/conference/usenixsecurity25/presentation/cai-yi)
  reports verified combinators and side-channel guarantees. Keep the
  small v0 parser and private diagnostic counts here. Early exits depend
  on input. No constant-time guarantee or use with observable secrets.
- [Wasmtime 53.0.0-dev, consume_fuel](https://docs.wasmtime.dev/api/wasmtime/struct.Config.html#method.consume_fuel)
  describes bounded execution with potentially imprecise charges on
  traps. Keep execution fuel separate from validation. Charge each
  attempted simulated step, including a trap. Exhaustion before
  attempting a step costs zero additional calls.

## Contract and proof

One immutable integer input, one owned twin and one supplied proposal
per fresh invocation. No search. Retain the original authority and
budget checks. Screen at 257 bits before decoding the reference or
comparing proposal bits. Both accepted streams fit 256 bits.
`parse_spec` relates the counted recursion to `decodeCodeFuel`.
Every supported twin has 21 instructions. `scan_eq` therefore permits
early refusal on any nonempty remainder at quota zero. Check the
entire reference shape, reconstruct the instructions locally and
require exact proposal encoding and translated fuel before trial.
The denominator stays outside the VM.

`walk_spec` preserves all prefix checks, including eager subtraction.
`run_eq` quantifies over all policies, inputs, jobs, journals and vetoes.
It preserves refusal or the entire receipt, including spare fuel and
execution charge. Veto still restores the prior journal and reruns the
reference. Steps visible to the caller still force reference execution.
No continuation, host update or persistent cache.

`ceiling_iff` gives tight uniform ceilings of **21 decodeInstr calls**
and **31 simulated step calls** for this algorithm. An all-zero twin
with a veto attains both and spends 31 execution instructions separately.
Counts exclude bit inspections within a decoder call, reconstruction,
equality tests, stack scans, integer width, allocations and elapsed time.
No bound on alternative algorithms or claim of host speedup.

## Bounded results

Lean 4.36.0 and Node v26.13.1. Nine layer pairs, five inputs, seven
magnitude caps, five slots, fuel 24/13, allowance 31, all permissions,
hidden steps and both vetoes. All 630 receipts matched the incumbent
and the independent oracle. It reconstructed the bits and predicted
the first excessive intermediate. There were 332 refusals, 14 reference
runs, 142 commits and 142 retries. Totals were 9,744 decoder attempts
and 10,654 simulated steps. The source-level baseline predicts 34,842
decoder attempts. Each screened twin costs 21 for lifting and 21 for
inspection. Successful reference inspection adds 21 for recompilation,
10 for trial inspection and one decode per executed instruction on
this grid. No wall-clock measurement.

Controls include 256/257-bit streams, 64 adds, a truncated final tag,
wrong proposal fuel, missing rights and insufficient stack. At x=7,
t=0, weights 5 and 7, denominator 3, rounding each weight before
multiplication in binary32 gives 27.999998092651367 versus 28 after
merging. Exact integer numerators give 84 in both cases. Keep this
boundary outside admission. Next check RV64 scratch liveness through
a bounded caller continuation.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompilePreflight
lake env lean -DwarningAsError=true tests/RecompilePreflight.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompilePreflight.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompilePreflight.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows = readFileSync(0,"utf8").trim().split("\n").map(s=>JSON.parse(s))
const push = n => "0001"+Number(n<0)+"1".repeat(Math.abs(n))+"0"
const unit = (t,w) => "00110"+push(t)+"0111"+push(0)+"00110"+push(t)+"01011001"+push(w)+"0110"
const fixtures = [[0,3,-2],[0,3,3],[3,1,1],[-3,-3,2],[0,5,7],[0,152,0],
  [0,153,0],[38,0,0],[-1,0,0]]
assert.equal(rows.length, fixtures.length)
let calls=0, baseline=0, decoded=0, simulated=0, refused=0, kept=0, commit=0, retry=0
for(const [i,[t,a,b,src,dst,actual]] of rows.entries()){
  assert.deepEqual([t,a,b],fixtures[i])
  assert.equal(src.join(""),unit(t,a)+unit(t,b)+"0100")
  assert.equal(dst.join(""),unit(t,a+b))
  const expected=[]
  for(const x of [-7,-1,0,2,7]) for(const cap of [3,5,6,7,12,84,2000]){
    const h=Math.max(0,x-t), v=0+h*a+h*b
    // Each entry is the new integer or a zero placeholder for the comparison.
    const values = w => [x,t,0,0,x,t,x-t,h,w,h*w]
    const fail = xs => xs.findIndex(y=>Math.abs(y)>cap)+1
    const first=fail([...values(a),...values(b),v]), second=fail(values(a+b))
    for(const veto of [false,true]){
      calls++
      if(Math.abs(x)>cap || src.length>256){
        refused++; expected.push([0,0,null]); continue
      }
      decoded+=21; baseline+=42
      if(first){
        refused++; simulated+=first; expected.push([21,first,null]); continue
      }
      baseline+=21+10
      const steps=second ? 21 : veto ? 31 : 10
      baseline+=steps
      if(second) kept++
      else if(veto) retry++
      else commit++
      const probes=21+(second || 10)
      simulated+=probes
      expected.push([21,probes,[steps,[[v,3],[-7,2]]]])
    }
  }
  assert.deepEqual(actual,expected)
}
const f=Math.fround
const twin=f(f(7*f(5/3))+f(7*f(7/3))), merged=f(7*f(12/3))
assert.ok(twin<28 && merged===28)
console.log({calls,baseline,decoded,simulated,refused,kept,commit,retry,twin,merged})
```
