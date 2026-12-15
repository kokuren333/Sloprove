# 2026-12-15 · Canonical Wasm payloads in one construction pass

**Question.** Can the narrow frame check preserve every Scan result and
charge only one logical list cell per payload byte, even when the
envelope is corrupt? Predict a tight ceiling of 124 and a counterexample
to using that count as a VM stack budget.

## Evidence and design

- [Isabelle/HOL tutorial, 2024, exercise 3.2.2](https://proofcraft.systems/isabelle/dist/Isabelle2024/doc/tutorial.pdf#page=47)
  motivates replacing append-based tree flattening with an accumulator.
  Generalize to every suffix and starting count. Put the add opcode first
  into the suffix, then prepend the right and left operands. This builds
  the original postfix order without reassociating VM evaluation.
- [Lean List.Basic, appendTR and append_eq_appendTR](https://github.com/leanprover/lean4/blob/master/src/Init/Data/List/Basic.lean)
  checked the two reversals in the compiled replacement. Tail recursion
  still traverses the left argument. Physical allocation and instruction
  counts cannot be inferred from a persistent-list copy model.
- [wasm-encoder, CodeSection::raw and Function::byte_len](https://docs.rs/wasm-encoder/latest/src/wasm_encoder/core/code.rs.html)
  checked separate size prefixes and buffered body reuse. Track the
  length while constructing the payload. Copying raw input through
  would lose the canonical spelling check. [W3C draft 2026-10-09, §5.1](https://www.w3.org/TR/2026/CRD-wasm-core-2-20261009/#binary-conventions)
  permits multiple spellings. This local grammar deliberately refuses
  padded immediates.

## Proof and limits

For each fixed IntSum, construct exactly `body t ++ [11]` from empty.
Built counts one per cons and the left length per append in addition
to both argument costs. No prebuilt payloads or mutation. With m
instruction bytes and a additions, minimum and payload_eq prove **L = U
= m + 1**, gap zero. The instrumented original charges two left-associated
appends per add, copying 2|left| + |right|, then m to attach end.
savings proves at least m + 6a fewer cells on every tree.

pack_eq recovers both lengths and the complete original frame.
parse_bound uses the canonical lengths of pending trees plus unread
bytes. A two-digit input may shorten. Even before the equality check,
no immediate grows. Across all byte lists, including refusals,
ceiling_iff proves **L = U = 124** for the least uniform ceiling of
Print.parse. A 64 followed by forty zero additions attains it.
A failed raw read costs zero payload cells. The 31-byte prefix, wide
fallback, output encoding, traversal, comparisons and VM replay are
outside this metric. Host memory, latency, energy and area remain unknown.

Use Print.recompile at fresh entry. Internal pack alone validates nothing.
lift_eq retains Scan's typed tree and node charge. recompile_eq proves
identical Wide refusal or output bytes and assigned fuel for all contracts
and budgets. Existing traps, peak limits, authorization, hidden step
requirement and spare VM fuel are unchanged. Engine execution is unproved.

## Bounded experiment

Lean 4.36.0 and Node v26.13.1. Both chain directions, six signed pairs,
0–40 additions (0–30 for all two-digit literals), 41 slots, magnitude
8192 and fuel 84. Every admitted case checks source compilation,
runEncoded on both sides and idempotence. JavaScript independently builds
both binaries, checks counts and executes actual bytes.

All 484 rows matched. The 472 grid cases totalled 655582 versus 29962
cells. At 41 zeros the two 154-byte inputs cost 5165 and 2825 versus
123 each. With 40 slots and 81 steps only the left chain passes. The
right needs 41. Additional Lean controls cover peak, fuel and policy.

Of 12 further rows, a wide standalone literal and a changed immediate
(24 becomes 25) passed. Three corrupted frames each cost 124 before
refusal. Truncation, oversize, underflow, extra operands and incomplete
immediate also failed. Node accepted two local refusals, padded 24 and
8192 + (−1), yielding 476 engine successes versus 474 local successes.
Next switch to an owned RV64 fixture with independent execution. Keep
the payload proof separate from future preflight accounting.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmPrint
lake env lean -DwarningAsError=true src/AxiomLang/RecompileWasmPrint.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileWasmPrint.lean
lake env lean -DwarningAsError=true tests/RecompileWasmPrint.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileWasmPrint.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWasmPrint.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
const rows = readFileSync(0,"utf8").trim().split("\n").map(s=>JSON.parse(s))
const hdr = [...Buffer.from("0061736d010000000105016000017f03020100070501016600000a","hex")]
const frame = ops => [...hdr,ops.length+4,1,ops.length+2,0,...ops,11]
function lit(v) {
  const a=[65]
  while (v < -64 || v > 63) { a.push(128 | (v & 127)); v >>= 7 }
  a.push(v & 127)
  return a
}
function run(bytes) {
  const b = Uint8Array.from(bytes)
  if (!WebAssembly.validate(b)) return null
  return new WebAssembly.Instance(new WebAssembly.Module(b)).exports.f()
}
let i=0, accepted=0, engine=0, oldTotal=0, newTotal=0
function check(bytes,old,cost,result=null,spare=0,actual=result) {
  const row=rows[i++]
  assert.deepEqual(row,[bytes,old,cost,result===null ? [] : frame(lit(result)),spare])
  assert.equal(run(row[0]),actual)
  if (actual!==null) engine++
  if (result!==null) { accepted++; assert.equal(run(row[3]),result) }
}
let full, base
for (const [a,b] of [[0,0],[64,-1],[-65,1],[63,1],[-64,-1],[64,-65]]) {
  for(let n=0; n<=(b===-65 ? 30 : 40); n++) for(const left of [true,false]) {
    let ops=lit(a), copied=0
    for(let k=0;k<n;k++) {
      const [l,r]=left ? [ops,lit(b)] : [lit(b),ops]
      copied+=2*l.length+r.length
      ops=[...l,...r,106]
    }
    const cost=ops.length+1, old=cost+copied+ops.length
    check(frame(ops),old,cost,a+n*b,84-2*n)
    oldTotal+=old; newTotal+=cost
    if(a===64 && b===-1 && n===40 && left) { full=frame(ops); base=old }
    if(a===0 && n===40) console.log({left,old,cost})
  }
}
console.log({i,oldTotal,newTotal,base})
for(const b of [full.with(0,1),full.with(27,126),full.with(29,124)]) check(b,base,124)
check(full.slice(0,-1),0,0)
check([...full,0],0,0)
check(frame([65,152,0]),5,3,null,0,24)
check(frame([...lit(8192),...lit(-1),106]),0,0,null,0,8191)
for (const ops of [[106],[65,0,65,0],[65,128]]) check(frame(ops),0,0)
check(frame(lit(8192)),0,0,8192,84)
check(full.with(32,193),base,124,25,4)
assert.equal(i,rows.length)
console.log({i,accepted,engine})
```
