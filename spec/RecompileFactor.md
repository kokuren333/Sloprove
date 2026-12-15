# 2026-12-15 · Exact rank-one bilinear readout

**Question.** Can we recover an integer row multiplier from owned v0
code and share one dot product? Predict at least 33 bits and six VM
instructions saved per acceptance. Expect a counterexample to each
one-sided magnitude check and to deploying the rewrite in binary32.

## Evidence and choice

- [Hadamard Product for Low-rank Bilinear Pooling, ICLR 2017, eq. 2](https://openreview.net/pdf?id=r1rhWnZkg#page=2)
  factors a bilinear score into projected inputs. Specialize to one
  component, zero bias and exact integer factors. Reject fitting or
  nonlinear activation between projections because either can change
  the specified function.
- [Floating Point and IEEE 754, CUDA 13.4.2, §§2.2–3](https://docs.nvidia.com/cuda/archive/13.4.2/floating-point/index.html)
  demonstrates operation-order dependence and distinguishes fused and
  separate rounding. Replay both emitted instruction orders with separate
  binary32 rounding and finite inputs.
- [LowRankArena, 2026-08-26, abstract](https://arxiv.org/abs/2608.26389)
  reports workload-dependent inference gains under aligned SVD comparisons.
  Keep arithmetic counts separate from host performance. No training,
  approximate SVD, external weights or GPU execution here.

## Scope and universal results

For four integer slots (x,z,y,w), `score` specifies (x,z) M (y,w)ᵀ.
Accept dense templates with first row (a,b) nonzero and second row
(ka,kb) for integer k. Decode at most 256 bits after a 257-bit screen.
Divide once at a nonzero pivot on valid inputs. Reconstruct the entire
dense code to check the proposal, including the other column.
`lift_iff` excludes swapped loads, extra instructions, noncanonical
encodings and even proportional rows requiring fractional k.

`eval_source` proves the typed shared form (ya+wb)(zk+x) exact.
`compile_source` and `execute` link both forms to AxiomVM. Empty stack,
at least four slots, fuel 19+r becomes 13+r with r spare. Only the
integer result and spare fuel are observed. `recompile_iff` requires
every operand at every prefix of both executions within the supplied
absolute cap. `recompile_sound` gives successful runEncoded equality
for arbitrary integer inputs. Recheck the cap for each new input.
Rejection authorizes neither run. No step visibility, timing contract,
effects or machine overflow semantics.

| AxiomVM cost | Dense | Shared |
|---|---:|---:|
| Instructions | 19 | 13 |
| Multiplications | 6 | 4 |
| Sufficient stack slots | 4 | 3 |
| Integer literals | 4 | 3 |
| v0 bits with S = abs(a)+abs(b) | 101 + S + abs(k) S | 68 + S + abs(k) |

For this function, all dense and shared templates compete over every
integer weight. Four basis probes force the matrix and the pivot forces
k. Since S ≥ 1, `minimum` and `bits_size` establish **L = U = 68 + S +
abs(k) bits**, gap zero, when admitted. Outside this grammar, e.g.
eliminating zero products, the optimum is unknown. A successful
preflight simulates 32 additional steps. No savings claim for a
single checked call, host memory, energy, latency or area.

## Bounded evidence

Lean 4.36.0 and Node v26.13.1 checked 120 matrices (a,b,k from −2
through 2 excluding the zero first row), each on 81 ternary inputs
and six stress cases. All 10,440 pairs passed at cap 10⁹. The independent
BigInt interpreter checked final bits, outputs and stack depths.
Total bits fell from 12,780 to 8,604 counting each pair once.
At cap 4, both fit in 8,994 cases, dense alone in 8, shared alone in
256 and neither in 1,182. Lean also checks nine rejected streams,
256/257 bits, type and lookup traps, stack overflow and short fuel.

Rounding each load and arithmetic operation with Math.fround yielded
80 numerical disagreements (signed zeros compare equal). With
a=b=k=−2 at (5592407,−1,3,0), dense returned −33554452 and shared
−33554456 against exact −33554454. Exclude rounded targets.
Next investigate isolated hosted reuse with immutable input and
cap binding, charging validation, execution and veto separately.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileFactor
lake env lean -DwarningAsError=true tests/RecompileFactor.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileFactor.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileFactor.md | sed '1d;$d')"
```

## Independent replay

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows=readFileSync(0,"utf8").trim().split("\n").map(s=>JSON.parse(s))
const grid=[], small=[-1,0,1], weights=[-2,-1,0,1,2]
for(const x of small) for(const z of small) for(const y of small) for(const w of small)
  grid.push([x,z,y,w])
grid.push([1,1,16777216,1],[16777216,1,1,2],[5592407,-1,3,0],
          [1,-2,0,-3],[-1,3,-2,1],[16777215,-8388607,1,2])

const unary=n=>"1".repeat(n)+"0", load=n=>"0011"+unary(n)
const imm=n=>"0001"+Number(n<0)+unary(Math.abs(n)), mul="0110", add="0100"
const dot=(a,b)=>load(2)+imm(a)+mul+load(3)+imm(b)+mul+add

function run(bits,env,steps,slots) {
  let pc=0, depth=0, count=0, peak=0n
  const read=()=>{assert(pc<bits.length); return bits[pc++]}
  const stack=[], f=Math.fround
  while(pc<bits.length){
    const op=8*read()+4*read()+2*read()+read()
    count++
    let v,t
    if(op===1 || op===3){
      const neg=op===1 && read()
      let n=0
      while(read()) n++
      assert(!neg || n>0)
      v=op===3 ? env[n] : BigInt(neg?-n:n)
      t=f(Number(v))
    }else{
      assert(op===4 || op===6)
      const [b,y]=stack.pop(), [a,x]=stack.pop()
      v=op===4?a+b:a*b
      t=f(op===4?x+y:x*y)
    }
    stack.push([v,t])
    depth=Math.max(depth,stack.length)
    if(v>peak) peak=v
    if(-v>peak) peak=-v
  }
  assert.deepEqual([count,depth,stack.length],[steps,slots,1])
  return [...stack[0],peak<=4n]
}

let n=0, before=0, after=0, diff=0, witness
const caps=[0,0,0,0]
for(const a of weights) for(const b of weights) if(a||b) for(const k of weights){
  const [u,v,h,src,dst,results]=rows[n++]
  assert.deepEqual([u,v,h,results.length],[a,b,k,grid.length])
  assert.equal(src.join(""),dot(a,b)+load(0)+mul+dot(k*a,k*b)+load(1)+mul+add)
  assert.equal(dst.join(""),dot(a,b)+load(1)+imm(k)+mul+load(0)+add+mul)
  before+=src.length
  after+=dst.length
  for(const [j,tuple] of grid.entries()){
    const env=tuple.map(BigInt), [x,z,y,w]=env
    const truth=x*y*BigInt(a)+x*w*BigInt(b)+z*y*BigInt(k*a)+z*w*BigInt(k*b)
    const [r,t,c]=run(src,env,19,4), [s,q,d]=run(dst,env,13,3)
    assert.deepEqual([r,s,...results[j]],[truth,truth,Number(truth),Number(c&&d)])
    caps[2*Number(c)+Number(d)]++
    if(t!==q){
      diff++
      witness??=[a,b,k,tuple,t,q,Number(truth)]
    }
  }
}
assert.equal(rows.length,n)
assert.deepEqual([n,before,after,caps,diff],[120,12780,8604,[1182,256,8,8994],80])
assert.deepEqual(witness,[-2,-2,-2,[5592407,-1,3,0],-33554452,-33554456,-33554454])
console.log({n,cases:n*grid.length,before,after,caps,diff,witness})
```
