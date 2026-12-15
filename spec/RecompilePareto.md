# 2026-12-15 · Pareto selection after validation

**Question.** Can an offline search preserve every eligible tradeoff and
every tie without letting an invalid cheap module suppress an alternative?
Does the existing replacement query ever need to choose between distinct
accepted modules?

**Hypothesis.** On the nine offers below a byte-only filter loses two
lower-fuel options. The original entry policy will refuse the entire pool.
Adding the correctly fueled literal should leave only that literal in both
queries.

## Evidence and choice

Checked on 2026-12-15, without downloading or running external code.

- [pymoo, Dominator.get_relation](https://raw.githubusercontent.com/anyoptimization/pymoo/main/pymoo/util/dominator.py)
  compares violation levels before componentwise costs. Use strict
  componentwise dominance with ties incomparable. Reject ranking by
  violation because even the least infeasible offer must fail.
- [DEAP, sortNondominated](https://raw.githubusercontent.com/DEAP/deap/master/deap/tools/emo.py)
  groups identical fitnesses and restores all individuals on a front.
  Keep all ties. For these small pools a stable filter needs neither
  lower ranks nor crowding-distance truncation.
- [AIJ 2026, abstract](https://www.sciencedirect.com/science/article/abs/pii/S0004370226000998)
  reports incomplete weighted-sum coverage on a discrete benchmark.
  Its theorem does not apply directly to Wasm. Avoid scalarization here
  since bytes and VM fuel have no agreed exchange rate.

## Scope and proof

One checker fixes target, contract, units and required evidence. It must
reject missing required costs and unmet obligations including authority,
security, confidentiality, quality, resource and recovery requirements.
The generic theorem is conditional on that checker. Compare complete
integer vectors, negating maximized scores. Never mix measured values and
bounds on one axis. Evaluate once per offer per frontier, then at most
m² pair tests for m successes. No claim about checker complexity.

In `AxiomProofs.Recompile.Pareto`, `frontier_iff` characterizes exactly
the eligible undefeated inputs. `discarded_covered` proves strict coverage
by a survivor via finite induction and transitivity. `lower_iff` transfers
coordinate floors back to the entire feasible pool. Optional `first?`
uses input priority among survivors. It returns none exactly when all
offers fail. No fallback runs.

Owned, pure, nullary Wide modules only. Fresh entry, no private inputs,
live transition, state migration or deployment. Keep original bytes
and budget. Offline require permission, unobserved steps, strictly fewer
bytes, nonincreasing assigned VM fuel and two successful monitor results
with equal signed value and spare fuel. This includes every stack and
magnitude check. With k spare, a tree with A additions needs 2A+1+k fuel.
`offline_sound` links the survivors to local Wasm and actual VM results.
The separate replacement checker uses unchanged Wide.accepts including
its 36-byte cap. By `first_replacement_iff` it returns precisely a present,
strictly smaller incumbent optimizer output. This certificate grants no
authority over a running system. Engine fuel and host costs are unknown.

## Results and reproduction

`RecompileParetoTests.trade_front` and `trade_bounds` certify the ordered
front for sign +1, two slots, magnitude 127, reference −75 at 52 bytes
and 16 fuel, first nine proposals in the script below. Two distinct
(47 bytes, 10 fuel) programs flank (46, 12). Separate coordinate minima
have zero gaps. No single survivor attains both. A 42-byte sum reaches
−150, a 35-byte literal has wrong spare fuel and a 34-byte zero is wrong.
No replacement qualifies. Offering (35, 4) closes this tradeoff.

Node v26.13.1 independently rebuilt the exact bytes, executed 20 valid
rows, rejected two truncated rows and compared a size-ordered sweep with
Lean across 112 pools and 1,064 offers. All agreed. Final-value equality
alone allowed 840 offers. Offline replay allowed 136 with 60 survivors.
Size alone after validation discarded 12 survivors. The original policy
found replacements in 36 pools. These are bounded checks, with no
engine proof or speed claim. Next use branching IR and an input-dependent
oracle to challenge validation beyond successful constant results.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompilePareto
lake env lean -DwarningAsError=true tests/RecompilePareto.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompilePareto.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompilePareto.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const input = readFileSync(0,'utf8').trim().split('\n').map(JSON.parse)
const forms = [[-25,-25,-25,0,0,0,0],[0],[-75],[-75],[-100,-50,75],
  [-100,25,0,0,0,0],[-100,25,0,0,0],[-120,75,70,-100],
  [-25,-25,-25,0,0],[-120,70,75,-100],[-75]]
const totals = {cases:0, offers:0, valueOnly:0, eligible:0, survivors:0,
  lostBySize:0, replacement:0, valid:0, malformed:0}
const leb = x => {
  const lo = x & 127, rest = x >> 7
  return rest === (lo & 64 ? -1 : 0) ? [lo] : [128|lo,...leb(rest)]
}
for (const sign of [-1,1]) {
  const [s,bytes,fuels] = input.shift()
  assert.equal(s,sign)
  assert.equal(bytes.length,forms.length)
  const rows = forms.map((xs,j) => {
    const values = xs.map(x => sign*x)
    const ops = values.flatMap((v,i) => [65,...leb(v),...(i?[106]:[])])
    const len = ops.length
    const expected = [...Buffer.from('0061736d010000000105016000017f03020100070501016600000a','hex'),
      len+4,1,len+2,0,...ops,11]
    if (j===3) expected.pop()
    assert.deepEqual(bytes[j],expected)
    const data = Uint8Array.from(bytes[j])
    const steps = 2*xs.length-1, fuel = steps+(j===2?2:3)
    assert.equal(fuels[j],fuel)
    if (j===3) {
      assert(!WebAssembly.validate(data))
      totals.malformed++
      return null
    }
    const v = new WebAssembly.Instance(new WebAssembly.Module(data)).exports.f()
    totals.valid++
    let sum = 0, peak = 0
    for (const x of values) {
      sum += x
      peak = Math.max(peak,Math.abs(x),Math.abs(sum))
    }
    assert.equal(v,sum)
    return {v,peak,steps,fuel,size:data.length,depth:xs.length>1?2:1,id:j-1}
  })
  for (const slots of [1,2]) for (const cap of [24,75,119,120,127,149,150])
  for (const fuel of [15,16]) for (const n of [9,10]) {
    const ref = {...rows[0],fuel}
    const pass = x => x.depth<=slots && x.peak<=cap && x.fuel>=x.steps
    const same = rows.slice(1,n+1).filter(x => x && x.v===ref.v)
    const ok = same.filter(x => pass(ref) && pass(x) && x.size<ref.size &&
      x.fuel<=fuel && x.fuel-x.steps===fuel-ref.steps)
    // Independent size-ordered sweep. Keep all equal minima in each byte bucket.
    const best = new Set()
    let limit = Infinity
    for (const size of [...new Set(ok.map(x=>x.size))].sort((a,b)=>a-b)) {
      const bucket = ok.filter(x=>x.size===size)
      const min = Math.min(...bucket.map(x=>x.fuel))
      if (min<limit) for (const x of bucket) if (x.fuel===min) best.add(x.id)
      limit = Math.min(limit,min)
    }
    const front = ok.filter(x=>best.has(x.id))
    const chosen = ok.filter(x=>x.size<=36).slice(0,1)
    const ids = xs => xs.map(x=>x.id)
    assert.deepEqual(input.shift(),[slots,cap,fuel,n,ids(ok),ids(front),ids(chosen)])
    totals.cases++
    totals.offers+=n
    totals.valueOnly+=same.length
    totals.eligible+=ok.length
    totals.survivors+=front.length
    totals.lostBySize+=front.filter(x=>x.size>Math.min(...ok.map(y=>y.size))).length
    totals.replacement+=chosen.length
  }
}
assert.equal(input.length,0)
console.log(totals)
```
