# 2026-12-15 · Merging two exact ReLU units in AxiomVM

**Question.** Can an offline lifter combine two copies of the same hidden
unit in an owned v0 stream and preserve a rational score for every integer
input? Predict a saving of at least 54 bits and 11 instructions per accepted
stream. Expect a numerical disagreement when each product rounds to binary32.

## Evidence and choice

- [Data-free Parameter Pruning, BMVC 2015, pp. 2–3](https://bmva-archive.org.uk/bmvc/2015/papers/paper031/paper031.pdf#page=3)
  gives the equal-weight case and the residual for unequal hidden weights.
  Adopt the sum of outgoing coefficients only for identical activations.
  A match at one input cannot establish that precondition.
- [Inverse-activation regression, v1, 2026-10-01](https://arxiv.org/abs/2610.02559v1)
  describes clustering and least-squares fitting in the abstract. That
  empirical sigmoid objective permits approximation. Here any output
  difference disqualifies a proposal.
- [No Soundness in the Real World, ICML 2025](https://proceedings.mlr.press/v267/szasz25a.html)
  distinguishes exact and deployed outputs and identifies operation order
  and precision in the abstract. Replay a separate rounded computation.
  No external code, data or model was used.

## Contract and proof

For integer x and threshold t let h = max(0,x−t). The output row has
weights a/D and b/D with integer numerators and shared D = d+1 for natural
d. The external denominator stays fixed. `merge_score` proves equality for
**every rational h**. `eval_source` and `readout` relate the typed integer
expression to this exact score. VM arithmetic is unbounded. Its eager select
evaluates x−t even below threshold, which is total here.

The offline pass checks at most 257 leading bits before decoding at most
256. One proposal from three immediates must match the entire decoded
instruction list. `recompile_iff` characterizes every success. Start with
one integer environment slot, an empty operand stack, at least five slots
and 21+k fuel. Keep the stack limit and assign 10+k fuel. `exec_code`
preserves k spare and `recompile_sound` proves equal successful runEncoded
results. Refusal authorizes no execution. No timing, magnitude monitor,
live transition, rounded target or untyped environment is covered.

| AxiomVM cost | Twin | Single |
|---|---:|---:|
| v0 bits | 104 + 4 abs(t) + abs(a) + abs(b) | 50 + 2 abs(t) + abs(a+b) |
| Instructions | 21 | 10 |
| Sufficient operand slots | 5 | 4 |
| Multiplications / output numerators stored | 2 / 2 | 1 / 1 |

For fixed t and integer output function, competitors are all one- and
two-unit templates at t. Input t+1 forces the effective numerator w.
By `minimum`, **L = U = 50 + 2 abs(t) + abs(w) bits**. Other VM programs
can do better, e.g. a literal for cancellation. No host memory, latency,
energy, area or model-quality claim.

## Results and reproduction

Lean 4.36.0 and Node v26.13.1 checked 243 pairs of artifacts at three
thresholds and both numerators from −4 to 4. All 5,103 executions agreed
with BigInt arithmetic and independent decoding of both streams. Total
size fell from 27,972 to 13,680 bits. Tests also cover the 256/257 split,
eight refused streams including negative zero and mismatched thresholds,
missing or mistyped input, overflow of the operand stack and short fuel.

With D = 2, rounding each operation separately gave **48 numerical
disagreements** (signed zeros counted equal). At t = 0, x = 5592407,
a = 3 and b = −2, the first product 8388610.5 rounds down to 8388610.
The twin returns 2796203 and the single returns the exact 2796203.5.
Keep this rule off rounded targets. Next, test isolated admission and
rollback where even an exact rewrite can change an intermediate peak.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileNeural
lake env lean -DwarningAsError=true tests/RecompileNeural.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileNeural.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileNeural.md | sed '1d;$d')"
```

## Independent replay

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows = readFileSync(0, "utf8").trim().split("\n").map(s => JSON.parse(s))
const samples = [...Array.from({length:17}, (_,i) => i-8),5592405,5592406,5592407,16777217]
const push = n => "0001" + Number(n<0) + "1".repeat(Math.abs(n)) + "0"
const block = (t,w) => "00110"+push(t)+"0111"+push(0)+"00110"+push(t)+"01011001"+push(w)+"0110"

// Independent interpreter for the emitted subset only.
function execute(bits,x,steps,peak) {
  const s = []
  let i=0, count=0, depth=0
  const read = () => { assert(i<bits.length); return bits[i++] }
  while (i<bits.length) {
    const op=8*read()+4*read()+2*read()+read()
    count++
    if (op===1) {
      const neg=read()
      let n=0n
      while (read()) n++
      assert(!neg || n>0n)
      s.push(neg ? -n : n)
    } else if (op===3) {
      assert.equal(read(),0)
      s.push(BigInt(x))
    } else {
      const b=s.pop(), a=s.pop()
      assert([4,5,6,7,9].includes(op))
      s.push(op===9 ? (s.pop()?a:b) : op===7 ? a<b : op===6 ? a*b : op===5 ? a-b : a+b)
    }
    depth=Math.max(depth,s.length)
  }
  assert.deepEqual([count,depth,s.length],[steps,peak,1])
  return s[0]
}
let n=0, before=0, after=0, differences=0, witness
const f=Math.fround
for (const t of [-3,0,2]) for (let a=-4;a<=4;a++) for (let b=-4;b<=4;b++) {
  const [u,v,w,src,dst,ys]=rows[n++]
  assert.deepEqual([u,v,w,ys.length],[t,a,b,samples.length])
  assert.equal(src.join(""),block(t,a)+block(t,b)+"0100")
  assert.equal(dst.join(""),block(t,a+b))
  before+=src.length
  after+=dst.length
  for (const [i,x] of samples.entries()) {
    const z=BigInt(x)-BigInt(t)
    const y=(z>0n?z:0n)*BigInt(a+b)
    assert.equal(BigInt(ys[i]),y)
    assert.equal(execute(src,x,21,5),y)
    assert.equal(execute(dst,x,10,4),y)
    const h=Math.max(0,f(f(x)-f(t)))
    const twin=f(f(h*f(a/2))+f(h*f(b/2)))
    const single=f(h*f(f(a/2)+f(b/2)))
    if (twin!==single) differences++
    if (t===0 && a===3 && b===-2 && x===5592407) witness=[twin,single]
  }
}
assert.equal(rows.length,n)
assert.deepEqual([n,before,after,differences],[243,27972,13680,48])
assert.deepEqual(witness,[2796203,2796203.5])
console.log({n,cases:n*samples.length,before,after,differences,witness})
```
