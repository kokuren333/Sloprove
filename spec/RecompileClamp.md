# 2026-12-15 · Signed clamp with a Wasm operand ceiling

**Question.** Can a lifted two-threshold clamp lose both Wasm branches
under a four-slot operand ceiling? Predict six bytes saved, a failure
for direct eager translation at four slots and successful replay after
reordering, including equality at the lower threshold.

## Research and decision

Checked 2026-12-15.

- [Wasm Core draft, 2026-12-08, §3.4.1.4](https://www.w3.org/TR/2026/CRD-wasm-core-2-20261208/)
  requires two values followed by an i32 condition for select. The
  [core tests, lines 44–50 and 255–258](https://raw.githubusercontent.com/WebAssembly/spec/main/test/core/select.wast)
  expect traps even in the unchosen operand. Restrict conversion to
  total reads, constants and comparisons. Count both live results.
- [Binaryen OptimizeInstructions, lines 3559–3570](https://raw.githubusercontent.com/WebAssembly/binaryen/main/src/passes/OptimizeInstructions.cpp)
  checks reorderability before swapping select arms to remove eqz.
  Here we swap to lower peak depth. Reversing strict order also
  changes the equality case, which needs a separate argument.
- [LLVM SelectOptimize, lines 217–240](https://raw.githubusercontent.com/llvm/llvm-project/main/llvm/lib/CodeGen/SelectOptimize.cpp)
  considers the opposite direction using predictability and loop
  costs. [A 2026-09-16 AArch64 regression report](https://github.com/llvm/llvm-project/issues/223947)
  disputes a branch choice on a data-dependent workload. Neither
  establishes latency on this Wasm target. Keep both tradeoffs.

## Specification and proofs

One typed expression, one integer input x. Return l below l, otherwise
x below h, otherwise h. Require −64 ≤ l < h ≤ 63. The inner result is
min(x,h). In the reordered select it is computed first, then l, then
l < x. At equality both results are l. Use signed comparison directly.

Fresh AxiomVM entry uses slot zero, an empty stack, at least five
operand slots and 11+k fuel. Both arms execute. The VM keeps k spare.
The canonical v0 code occupies 55 + 2|l| + 2|h| bits, at most 309.
The VM lift bounds the scan before decoding and checks every opcode.
The Wasm lift accepts exactly the three canonical encodings below,
including the unary f export, section lengths and repeated constants.
No imports, effects, memory or extra locals. Check signed i32 range
before host conversion. The local semantics interprets the recovered
Wasm tree. Engine decoding and correctness remain external assumptions.

| Schedule | Complete bytes | Peak operands |
|---|---:|---:|
| Nested if | 57 | 2 |
| Eager in source arm order | 51 | 5 |
| Eager reordered | 51 | 4 |

`execute_iff` proves exact peaks for every input. Count logical operands
only. Labels, frames, heap, timing, energy and area remain unpriced.
No VM fuel conversion or timing, branch trace or deployment guarantee.
Reject unsupported or excessive sources without fallback. For each
eligible source, minimize complete bytes and break ties by depth.
`identify` recovers both thresholds from signed extremes. `minimum`
closes the byte bounds across these three schedules at every supported
threshold pair. Two or three slots force 57 bytes. Four or more allow
51. Below two there is no feasible module. `on_frontier` proves the
choice survives the [Pareto filter](RecompilePareto.md) in every pool
containing it. General Wasm and mixed schedules remain open.

## Bounded controls

Lean 4.36.0 and Node v26.13.1. Compile, encode and lift all 21 ordered
intervals from seven cutoffs. Recompile actual nested and eager bytes.
Check all signed bytes plus four i32 endpoints and neighbors. Node
rebuilds both encodings, tracks operand depth and runs all three
modules against the median of three integers. All 5,460 VM cases
and 16,380 engine calls matched. Nested to reordered totals fell from
1,197 to 1,071 bytes. Wrapping subtraction gave 30 wrong answers.
Raw JS calls at 2³¹ wrapped to INT_MIN in all 21 compact modules.

Lean refused seven VM streams and eleven Wasm controls. Six modules
failed engine validation. For [−1,1], unsigned comparison passed at −2
but failed at zero. A wrong literal and reversed predicate failed at −2.
With an unreachable middle arm at −2 the nested module returned −1
and eager evaluation trapped. Also tested short fuel, stack overflow,
wrong input type, absent input and an over-budget source with a feasible
rewrite. Next rotate to held-out offline review with rare changes,
quality checks and whole-task cost accounting.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileClamp
lake env lean -DwarningAsError=true tests/RecompileClamp.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileClamp.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileClamp.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows=readFileSync(0,"utf8").trim().split("\n").map(JSON.parse)
const bad=rows.pop(), cuts=[-64,-63,-1,0,1,62,63]
const pairs=cuts.flatMap(l=>cuts.filter(h=>l<h).map(h=>[l,h]))
const xs=[-2147483648,-2147483647,...Array.from({length:256},(_,i)=>i-128),
  2147483646,2147483647]
const push=n=>"0001"+Number(n<0)+"1".repeat(Math.abs(n))+"0"
const head=Buffer.from("0061736d0100000001060160017f017f03020100070501016600000a","hex")
const frame=ops=>[...head,ops.length+4,1,ops.length+2,0,...ops,11]
const fn=b=>new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(b))).exports.f
function peak(b){
  let d=0,m=0
  const frames=[]
  for(let i=32;i<b.length;i++){
    switch(b[i]){
      case 32: case 65: d++; i++; break
      case 72: d--; break
      case 27: d-=2; break
      case 4: frames.push(--d); i++; break
      case 5: assert.equal(d,frames.at(-1)+1); d--; break
      case 11: assert.equal(d,(frames.pop()??0)+1); break
      default: assert.fail()
    }
    m=Math.max(m,d)
  }
  assert.equal(frames.length,0)
  return m
}
assert.equal(rows.length,pairs.length)
let cases=0,wrap=0,before=0,after=0
for(const [i,[l,h,bits,b,a,r,values]] of rows.entries()){
  assert.deepEqual([l,h],pairs[i])
  const X="00110",L=push(l),H=push(h)
  assert.equal(bits.join(""),X+L+"0111"+L+X+H+"0111"+X+H+"10011001")
  const x=[32,0],lo=[65,l&127],hi=[65,h&127]
  const inner=[...x,...hi,...x,...hi,72,27]
  assert.deepEqual(b,frame([...x,...lo,72,4,127,...lo,5,...x,...hi,72,4,127,...x,5,...hi,11,11]))
  assert.deepEqual(a,frame([...lo,...inner,...x,...lo,72,27]))
  assert.deepEqual(r,frame([...inner,...lo,...lo,...x,72,27]))
  assert.deepEqual([b,a,r].map(peak),[2,5,4])
  const fs=[b,a,r].map(fn)
  assert.equal(values.length,xs.length)
  for(const [j,u] of xs.entries()){
    const y=[u,l,h].sort((a,b)=>a-b)[1]
    assert.equal(values[j],y)
    for(const f of fs) assert.equal(f(u),y)
    const wrong=((u-l)|0)<0?l:((u-h)|0)<0?u:h
    wrap+=Number(wrong!==y)
    cases++
  }
  assert.equal(fs[2](2147483648),l)
  before+=b.length
  after+=r.length
}
assert.equal(bad.length,11)
bad.forEach((b,i)=>assert.equal(WebAssembly.validate(Uint8Array.from(b)),i<5))
assert.equal(fn(bad[0])(-2),-1)
assert.equal(fn(bad[0])(0),-1)
assert.equal(fn(bad[1])(-2),0)
assert.equal(fn(bad[2])(-2),-2)
assert.equal(fn(bad[3])(-2),-1)
assert.throws(()=>fn(bad[4])(-2),WebAssembly.RuntimeError)
assert.ok(wrap>0)
console.log({cases,wrap,before,after})
```
