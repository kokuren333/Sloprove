# NES reset LDA/EOR to packed Wasm · 2026-12-15

Can a single call replace two immediate steps when only final A/P is
requested? Predict equality for every byte status and a smaller standalone
artifact for each block. Predict failure if the LDA checkpoint matters.

## Evidence checked 2026-12-15

- [Py65 master, FlagsNZ, opEOR, instructions A9 and 49](https://raw.githubusercontent.com/mnaberez/py65/master/py65/devices/mpu6502.py)
  charges two cycles for each immediate operation. XOR reads live A and
  replaces just N/Z. Adopt sequential flag updates for the oracle.
  The general 6502 model gives no PRG mapping guarantee.
- [SingleStepTests NES 6502 main, Guide and Memory](https://raw.githubusercontent.com/SingleStepTests/65x02/main/nes6502/README.md)
  separates initial and final registers from per-cycle bus operations.
  Keep both instruction boundaries for comparison. Its flat RAM assumption
  misses bank aliases, so copy the PRG windows separately for owned images.
  The [cycle-stepped NES implementation overview](https://github.com/Nicolfo/nes-emulator)
  describes interrupt polling and DMA interactions. Only the overview was
  available. Exclude such observations from fusion.
- [W3C WebAssembly Core 1.0 §5.2.2](https://www.w3.org/TR/wasm-core-1/#integers)
  encodes uninterpreted integers as signed LEB128 with bounded padding.
  Reuse the [literal decoder](RecompileNESWasm.md). Exact binary identity
  would reject equivalent zero padding. Validation of structure alone
  accepts a changed literal. No external code or test vectors were run.

## Contract and proof

Call `Recompile.NES.compileResetLDAEOR data pc observeLDA` for an immutable
owned [mapper-zero block](RecompileNESLDAEOR.md). The host must rule out
interrupts, DMA, bus observation, partial execution and other events between
steps. Require a fresh lift of A9 x 49 y, matching post-reset PC and
`observeLDA = false`. Refuse otherwise. For inspection use the checked
two-step model subject to its own admission rules.

The export `f(p:i32) → i32` takes P in 0..255. The shared IntSum gives
v = x XOR y. Return 256v + (P & 125) + (v & 128) + 2[v=0].
`lda_flags_overwrite` eliminates the first flag update.
`compileResetLDAEOR_correct` links actual emitted bytes in the restricted
interpreter to final packed A/P. X/Y/SP remain unchanged, PC advances
four modulo 65536 and cycles increase by four in the CPU model. The host
accounts for these separately. No VM fuel conversion. Exactly two free
operand slots suffice, excluding parameters, labels and frames. Fewer
return none. `checkResetLDAEOR_iff` characterizes acceptance of proposed
bytes by fresh compilation success and agreement for every byte P and
slot count. Revalidate after edits.

One emission per lift. In the five-operation fixed frame with one to three
digits including padding, U = L = 42 bytes for v=0, 43 for 1..31 and 44
otherwise. Gap zero by `lda_eor_wasm_size` and `lda_eor_wasm_minimum`.
At P=0 and two slots, the output forces the literal. Other program forms,
latency, total memory, energy and area remain open.

## Results and handoff

Lean 4.36.0 checked 131,072 synthetic $BFFE blocks across both widths
and all operand pairs, one status (x+y modulo 256) per block. Node
v26.13.1 compared both forms to a sequential JS oracle across all 256
statuses per block, 33,554,432 cases with zero mismatches. Reuse instances
only for identical bytes. The experimental baseline calls the existing
LDA module then a separate EOR module on packed A/P. Summing standalone
bytes per block without deduplication gave 14,892,544 for the pair and
5,750,272 fused. Each fused artifact was smaller. No speed measurement.

At P=FF, x=y=80 and x=y=00 (hex) gave 80FD and 007F after LDA, both
007F after EOR. All 512 width/status comparisons exposed the hidden
difference. Lean guards checked checkpoint refusal, stale and corrupted
bytes, padding, capacity, both size transitions, malformed images,
wrong PC, wrap and one-bank $BFFB/$BFFD conflicts.

Product can offer final register inspection under this contract. Engine
correctness, browser integration, runtime replacement and playability
remain unverified. Next measure offline review costs on held-out edits,
including a checkpoint policy change that invalidates a cached decision.

## Offline replay

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileNESFusion
lake env lean -DwarningAsError=true src/AxiomLang/RecompileNESFusion.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileNESFusion.lean
lake env lean -DwarningAsError=true tests/RecompileNESFusion.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileNESFusion.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileNESFusion.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict';
import {createInterface} from 'node:readline';
const input=createInterface({input:process.stdin})[Symbol.asyncIterator]();
const next=async()=>JSON.parse((await input.next()).value);
const cache=new Map();
function load(bytes) {
  const key=bytes.join(',');
  if(!cache.has(key)) {
    const m=new WebAssembly.Module(Uint8Array.from(bytes));
    assert.deepEqual(WebAssembly.Module.imports(m),[]);
    assert.deepEqual(WebAssembly.Module.exports(m),[{name:'f',kind:'function'}]);
    cache.set(key,new WebAssembly.Instance(m).exports.f);
  }
  return cache.get(key);
}
const flags=(p,v)=>(p&0x7d)|(v&128)|(v===0?2:0);
const second=[];
for(let y=0;y<256;y++) {
  const bytes=await next();
  second.push([load(bytes),bytes.length]);
}
let blocks=0,calls=0,pairBytes=0,fusedBytes=0,hidden=0;
for(const banks of [1,2]) {
  const [size,h,vec,vector,j]=await next();
  assert.deepEqual([size,h,vec,vector,j],[16+16384*banks,
    [78,69,83,26,banks,...Array(11).fill(0)],12+16384*banks,[254,191],banks===1?16:16400]);
  let zeroMid,zeroFinal;
  const file=Buffer.alloc(size), cpu=Buffer.alloc(65536);
  file.set(h); file.set(vector,vec);
  for(let x=0;x<256;x++) {
    const first=await next(), lda=load(first);
    for(let y=0;y<256;y++) {
      const [fetch,b,word]=await next();
      assert.deepEqual(fetch,[169,x,73,y]);
      file.set(fetch.slice(0,2),16398); file.set(fetch.slice(2),j);
      cpu.set(file.subarray(16,16400),0x8000);
      cpu.set(file.subarray(-16384),0xc000);
      const pc=cpu.readUInt16LE(0xfffc);
      assert.deepEqual([pc,cpu[pc],cpu[pc+2]],[0xbffe,169,73]);
      const a=cpu[pc+1], mask=cpu[pc+3], v=a^mask;
      const [eor,n]=second[mask], f=load(b);
      if(x===0 && y===0) { zeroMid=lda; zeroFinal=f; }
      assert.equal(b.length,v===0?42:v<32?43:44);
      assert.ok(b.length<first.length+n);
      pairBytes+=first.length+n; fusedBytes+=b.length;
      for(let p=0;p<256;p++) {
        const q=flags(p,a), expected=(v<<8)|flags(q,v);
        const mid=lda(p), out=f(p);
        assert.equal(mid,(a<<8)|q);
        assert.equal(eor(mid),expected);
        assert.equal(out,expected);
        if(p===((x+y)&255)) assert.equal(word,expected);
        if(x===128 && y===128) {
          assert.notEqual(mid,zeroMid(p));
          assert.equal(out,zeroFinal(p));
          hidden++;
        }
        calls++;
      }
      blocks++;
    }
  }
}
assert.equal((await input.next()).done,true);
assert.deepEqual([blocks,calls,hidden,cache.size],[131072,33554432,512,512]);
assert.deepEqual([pairBytes,fusedBytes],[14892544,5750272]);
console.log({blocks,calls,hidden,pairBytes,fusedBytes});
```
