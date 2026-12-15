# 2026-12-15 · Hosted admission for exact max pooling

**Question.** Can a fresh call decide all prefix limits for either
[residual](RecompilePool.md) without VM simulation, then survive a late
veto with one publication? Predict that input caps alone miss a discarded
difference, that the direct peak never exceeds the reference peak, and
that the least reserve for staging with retry is 16 instructions.

## Primary evidence and choice

- Wasmtime 53.0.0-dev [Store::set_fuel](https://docs.wasmtime.dev/api/wasmtime/struct.Store.html#method.set_fuel)
  specifies exhaustion traps and some zero-cost instructions.
  [Config::consume_fuel](https://docs.wasmtime.dev/api/wasmtime/struct.Config.html#method.consume_fuel)
  warns that a trap can leave imprecise charges. Use an explicit reserve,
  reject failing executions before staging and derive charges from
  AxiomVM's own remaining fuel. Epoch deadlines cannot certify this count.
- SQLite [ON CONFLICT](https://www.sqlite.org/lang_conflict.html),
  checked 2026-12-15. ABORT preserves earlier statements and undoes the
  current statement for applicable violations. FAIL can retain earlier
  row changes in that same statement. Choose invocation-local restoration.
  Partial publication would duplicate effects on retry. Neither source
  establishes retry rights or VM stack safety.

## Contract and proof

One immutable pair of exact integers, empty stack, prior journal and
one supplied proposal. `probe_iff` equates the arithmetic check to
successful `exec` at **every** prefix with the existing hosted stack
predicate. The ceilings below are necessary and sufficient.

| Form | VM fuel | Slots | Maximum integer magnitude |
|---|---:|---:|---|
| Either residual | ≥10 | ≥4 | max(abs(x), abs(y), abs(x−y)) |
| Direct | ≥6 | ≥3 | max(abs(x), abs(y)) |

Require read and publish rights, reference admission and at least ten
execution steps before any run. `reference_safe` proves the certified
direct job also fits. `eligible_iff` requires its exact bits and fuel,
replacement and retry rights, hidden steps and reserve ≥16. Retain
10+k versus 6+k job fuel with k spare. Reject malformed references.
On proposal mismatch or denied replacement, only an admitted reference
can run. Preflight screens 51 source bits, decodes at most 50, screens
31 proposal bits and compares at most 30 after screening. It simulates
zero VM instructions. Host integer arithmetic (including the difference),
parsing, comparison, and staging decodes are outside the execution metric.

`dispatch_eq` and `dispatch_sound` preserve refusal or publish exactly
one maximum and spare fuel on the old journal. Visible step counts force
the reference. A private commit costs six instructions. A veto restores
the snapshot and reruns the reference, retaining the six already charged.
`minimum` proves **L = U = 16** for the worst case over both outcomes
of that fixed protocol. An allowance of 15 permits only the reference.
No live updates, concurrency, floating point, secret inputs, timing
observation, physical memory, energy, area or deployment guarantee.

## Results and handoff

Lean 4.36.0 and Node v26.13.1. Replay both compiled streams and the
recompiled output with an independent decoder, stack trace and maximum
oracle. All 2,880 receipts or refusals matched across 36 input pairs,
five caps, four reserves and both veto values per orientation. There
were 1,524 refusals, 904 reference-only calls, 226 commits and 226 retries.
Checking only direct peaks with enough reference allowance misses 144
reference violations. Show users skip y at (−8,8) or skip x at (8,−8).
Prefix seven holds −16 despite output 8. Cap 8 refuses, cap 16 permits
trial. Lean also checks rights, short fuel, three slots, truncations,
trailing bits and a wrong program returning the expected value.

**Negative result.** This balanced veto grid spent 14,012 execution
steps against 13,560 for admitted references alone. For n staged calls
and v vetoes, 6n+10v beats 10n only when 5v < 2n. Keep reference
execution available. No wall-time savings inferred. Next rotate to
verified Wasm subset diagnostics with an engine-valid refusal witness.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompilePoolHosted
lake env lean -DwarningAsError=true tests/RecompilePoolHosted.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompilePoolHosted.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompilePoolHosted.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows=readFileSync(0,"utf8").trim().split("\n").map(s=>JSON.parse(s))
const load=["00110","001110"], inputs=[-8,-1,0,1,3,8]
function trace(bits,x,y){
  const env=[x,y], stack=[], magnitudes=[]
  let i=0, depth=0
  const bit=()=>{assert(i<bits.length); return bits[i++]}
  while(i<bits.length){
    const op=8*bit()+4*bit()+2*bit()+bit()
    if(op===3){
      let j=0
      while(bit()) j++
      assert(j<2)
      stack.push(env[j])
    }else if(op===1){
      assert.equal(bit()+bit(),0)
      stack.push(0)
    }else{
      const b=stack.pop(),a=stack.pop()
      assert(Number.isInteger(a)&&Number.isInteger(b))
      assert([4,5,7,9].includes(op))
      if(op===9){
        const cond=stack.pop()
        assert.equal(typeof cond,"boolean")
        stack.push(cond?a:b)
      }else stack.push(op===7?a<b:op===4?a+b:a-b)
    }
    depth=Math.max(depth,stack.length)
    magnitudes.push(Math.max(0,...stack.filter(Number.isInteger).map(Math.abs)))
  }
  assert.deepEqual(stack,[Math.max(x,y)])
  return {depth,magnitudes,n:magnitudes.length,value:stack[0]}
}
assert.equal(rows.length,2)
let cases=0,refused=0,fallback=0,commit=0,retry=0,missed=0,spent=0,baseline=0
for(const [index,[src,dst,fuel,actual]] of rows.entries()){
  const a=load[index],b=load[1-index]
  assert.equal(src.join(""),a+b+"0111000100"+a+b+"01011001"+b+"0100")
  assert.equal(dst.join(""),load[0]+load[1]+"0111"+load[1]+load[0]+"1001")
  let i=0
  for(const x of inputs) for(const y of inputs){
    const r=trace(src,x,y), d=trace(dst,x,y)
    assert.deepEqual([r.n,r.depth,d.n,d.depth,fuel],[10,4,6,3,9])
    for(const cap of [0,3,8,15,16]) for(const reserve of [9,10,15,16])
    for(const veto of [false,true]){
      cases++
      const fits=t=>t.magnitudes.every(m=>m<=cap)
      if(reserve>=r.n && fits(d) && !fits(r)) missed++
      if(reserve<r.n || !fits(r)){
        refused++
        assert.equal(actual[i++],null)
        continue
      }
      baseline+=r.n
      const tryDirect=fits(d) && reserve>=r.n+d.n
      const charge=tryDirect?d.n+(veto?r.n:0):r.n
      if(!tryDirect) fallback++
      else if(veto) retry++
      else commit++
      spent+=charge
      const [chosen,start]=tryDirect&&!veto?[d,fuel]:[r,13]
      assert.deepEqual(actual[i++],[charge,[[chosen.value,start-chosen.n],[-7,2],[5,0]]])
    }
  }
  assert.equal(i,actual.length)
}
console.log({cases,refused,fallback,commit,retry,missed,spent,baseline})
```
