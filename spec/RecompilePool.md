# 2026-12-15 · Eliminating a residual ReLU for max pooling

**Question.** Can either orientation of ReLU(x−y)+y be lifted from owned
v0 bits and reduced to a smallest exact two-input maximum? Predict 30 bits,
four steps saved and a finite binary32 disagreement even on representable inputs.

## Evidence and choice

- [Expressivity of ReLU-Networks under Convex Relaxations, ICLR 2024](https://proceedings.iclr.cc/paper_files/paper/2024/file/6ddc001d07ca4f319af96a3024f6dbd1-Paper-Conference.pdf)
  gives the identity and explains in its conclusion why single-neuron
  convex relaxation cannot precisely express this maximum. Adopt the
  scalar identity in reverse. Prove it by order cases on exact integers
  instead of inferring equality from interval bounds.
- [Lipschitz-Based Robustness Certification Under Floating-Point Execution,
  v7, 2026-11-07](https://arxiv.org/abs/2603.13334v7) reports in the abstract
  that even exact real-arithmetic certification can fail on rounded
  execution. Its separate deviation budget addresses robustness. This
  contract requires equality, so test rounded traces separately and
  exclude that target on disagreement.

## Checked scope

`pool` specifies max on two unbounded integers. Lift exactly two complete
templates with opposite skip inputs, after inspecting at most 51 leading
bits and decoding at most 50. No caller tail is accepted by the lifter.
One direct candidate. Empty stack, two integer environment slots, no
effects. Eager select computes even a discarded difference.

| AxiomVM | v0 bits | Steps | Stack slots | Integer add/sub |
|---|---:|---:|---:|---:|
| Skip y | 50 | 10 | 4 | 2 |
| Skip x | 49 | 10 | 4 | 2 |
| Direct | 30 | 6 | 3 | 0 |

`recompile_iff` requires four slots and fuel 10+k, assigns 6+k and leaves
the stack ceiling unchanged. `execute` and `continuation` preserve k and
the entire outcome of any separately linked instruction suffix, including
traps and exhaustion. Refusal grants no fallback. No magnitude ceiling,
timing observation, physical memory, energy, area or model-quality claim.

**L = U = 30 bits.** `minimum` covers every compiled typed tree over
the two slots, arbitrary integer literals, addition, subtraction,
multiplication and nested less-than selects implementing max everywhere.
Below 30 bits every such tree has equal output parity at (0,−1) and
(0,1). Arithmetic preserves congruence. A gate spends eight bits plus
four children of at least five bits each. With at most one extra bit,
either its comparison or its two arms consist solely of slot zero.
Max gives 0 and 1. The direct tree attains the bound. Arbitrary VM
programs and other encodings remain outside the proof.

## Replay

Lean 4.36.0 and Node v26.13.1 agreed with the independent maximum on
338 pairs of executions (13×13 inputs per orientation). Lean rejected
all 99 one-bit flips, a swapped skip passing ties, truncations, trailing
data and insufficient budgets. Tests include missing and mistyped inputs
outside the contract. With separately rounded binary32 operations,
16 pairs disagreed. For skip y at (1,−16777216), the difference rounds
to 16777216 and the residual returns zero. Direct selection returns one.
All inputs in this replay are exactly representable. Next check hosted
rollback and peak admission, including a discarded subtraction that
exceeds the cap despite a small output.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompilePool
lake env lean -DwarningAsError=true tests/RecompilePool.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompilePool.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompilePool.md | sed '1d;$d')"
```

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows=readFileSync(0,"utf8").trim().split("\n").map(s=>JSON.parse(s))
const inputs=[-16777216,-16777215,-8,-3,-2,-1,0,1,2,3,8,16777215,16777216]
const load=["00110","001110"], f=Math.fround
function run(bits,env,count,depth,rounded){
  const s=[]
  let i=0,n=0,d=0
  const read=()=>{ assert(i<bits.length); return bits[i++] }
  while(i<bits.length){
    const op=8*read()+4*read()+2*read()+read()
    n++
    if(op===1){
      assert.equal(read(),0)
      assert.equal(read(),0)
      s.push(rounded?0:0n)
    }else if(op===3){
      let j=0
      while(read()) j++
      assert(j<2)
      s.push(rounded?f(env[j]):BigInt(env[j]))
    }else{
      const b=s.pop(),a=s.pop()
      assert([4,5,7,9].includes(op))
      if(op===9) s.push(s.pop()?a:b)
      else if(op===7) s.push(a<b)
      else {
        const z=op===4?a+b:a-b
        s.push(rounded?f(z):z)
      }
    }
    d=Math.max(d,s.length)
  }
  assert.deepEqual([s.length,n,d],[1,count,depth])
  return s[0]
}

assert.equal(rows.length,2)
for(const [i,[src,dst,ys]] of rows.entries()){
  const a=load[i], b=load[1-i]
  assert.equal(src.join(""),a+b+"0111000100"+a+b+"01011001"+b+"0100")
  assert.equal(dst.join(""),load[0]+load[1]+"0111"+load[1]+load[0]+"1001")
  let n=0,diff=0,witness
  for(const x of inputs) for(const y of inputs){
    const v=[x,y], z=Math.max(x,y)
    assert.equal(ys[n++],z)
    assert.equal(run(src,v,10,4,false),BigInt(z))
    assert.equal(run(dst,v,6,3,false),BigInt(z))
    const r=run(src,v,10,4,true), t=run(dst,v,6,3,true)
    assert.equal(t,z)
    if(r!==t) diff++
    if(v[i]===1 && v[1-i]===-16777216) witness=[r,t]
  }
  assert.deepEqual(witness,[0,1])
  assert.deepEqual([n,ys.length,diff],[169,169,8])
  console.log({i,n,diff,witness})
}
```
