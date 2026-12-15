# NES reset LDA followed by EOR · 2026-12-15

Can A9 x 49 y cross the mapper-zero window boundary at $BFFD on
both layouts and produce the same register trace? **No.** The proposed
one-bank fixture conflicts with its own reset vector. At $BFFE we
predict agreement for every x, y and carry on both layouts.

## Sources checked 2026-12-15

- [Py65 master, MPU.step, FlagsNZ, opEOR and inst_0x49](https://raw.githubusercontent.com/mnaberez/py65/master/py65/devices/mpu6502.py)
  XORs the immediate into live A, replaces N and Z, advances past both
  bytes and charges two cycles. Adopt this instruction boundary.
  [6502 timing discussion of EOR #$FF](https://github.com/iliak/nes/blob/master/doc/6502_cpu.txt)
  describes a third phase overlapping the following opcode fetch.
  Adding three per EOR would double count that overlap. Neither
  instruction totals nor this register model measure elapsed bus time.
- [JSNES master, Mapper0.loadPRGROM and loadRomBank](https://raw.githubusercontent.com/bfirsh/jsnes/master/src/mappers/mapper0.js)
  copies bank zero into both windows for one bank, otherwise zero and
  one. Use copies in the oracle and independent address translation
  in Lean. Reject larger counts under the [strict layout](RecompileNES.md).
  Contiguous physical slicing can run into CHR or EOF.
  Only source inspection was used.

## Admission and observations

For immutable owned images, call `Recompile.NES.liftResetLDAEOR` then
`stepLDAEOR` with that fresh record and matching post-reset PC.
`liftResetLDAEOR_iff` specifies both opcodes, both operands and all
absolute positions in PRG. The implementation rechecks the header
after the [prefix lift](RecompileNESLDA.md). Never accept a shorter
block on successor failure or reuse a lift after edits.

`bffd_conflict` proves that for one bank, $BFFD selects file offset
16,397, also the high byte at $FFFD. Selecting this entry requires BF.
Writing A9 instead changes the entry to $A9FD. With two banks the
vector starts at 32,780. At $BFFD, starting from A=42 and P=FF,
80 XOR 80 gives A=00 and P=7F, while 00 XOR 80 gives A=80 and P=FD
(hex). Both finish at $C001.

`stepLDAEOR_correct` gives the [LDA](RecompileNESLDA.md) checkpoint
and final A=x XOR y, recomputed N/Z, preserved other status bits and
X/Y/SP, PC+4 modulo 65536 and four modeled cycles. For final A alone,
emit one closed IntSum literal. `lda_eor_run_bits`, `lda_eor_vm_limits`
and `lda_eor_vm_minimum` give U=L=A+6 encoded bits, gap zero among
equivalent closed IntSum lowerings. One slot and one fuel suffice.
Zero fuel exhausts and zero slots with one fuel traps. This does not
translate NES cycles into VM fuel. Read minima, latency, memory,
energy and area remain unknown.

## Results and handoff

Lean 4.36.0 and Node v26.13.1 matched 131,072 synthetic blocks at
$BFFE. All byte pairs, both widths and P=FE/FF gave 262,144 matching
traces from A=42, X=11, Y=22, SP=FD (hex), cycles 1000. PC reached
$C000 then $C002 at 1002 and 1004. The contiguous baseline missed
65,536 opcodes. Using stale A failed 261,120 traces and clearing
carry failed 131,072. At x=80 hex the oracle checked all 512 VM
streams and results. Lean guards also exercised the $BFFD cases,
a CHR decoy, a vector operand at $FFF9, wrap past $FFFF, wrong PC,
unsupported EA, length errors, trainer and NES 2.0 flags.

Product can display both checkpoints and physical positions. Report
only a register model and a VM accumulator projection. Reset timing,
interrupts, DMA, browser integration, replacement and playability remain
outside scope. Next compare a fused Wasm projection with two explicit
steps, requiring an unobservable intermediate state for fusion.
The [single-load Wasm guarantee](RecompileNESWasm.md) is unchanged.

## Offline replay

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileNESLDAEOR
lake env lean -DwarningAsError=true src/AxiomLang/RecompileNESLDAEOR.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileNESLDAEOR.lean
lake env lean -DwarningAsError=true tests/RecompileNESLDAEOR.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileNESLDAEOR.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileNESLDAEOR.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict';
import {createInterface} from 'node:readline';
const input=createInterface({input:process.stdin})[Symbol.asyncIterator]();
const next=async()=>JSON.parse((await input.next()).value);
const flags=(p,v)=>(p&125)|(v&128)|(v===0?2:0);
let blocks=0, traces=0, streams=0, linearMiss=0, stale=0, dropCarry=0;
for (const banks of [1,2]) {
  const [size,h,vec,vector,j]=await next();
  assert.deepEqual([size,h,vec,vector,j],[16+16384*banks,
    [78,69,83,26,banks,...Array(11).fill(0)],12+16384*banks,[254,191],banks===1?16:16400]);
  const file=Buffer.alloc(size), cpu=Buffer.alloc(65536);
  file.set(h); file.set(vector,vec);
  for(let a=0;a<256;a++) for(let b=0;b<256;b++) {
    const data=await next(), [fetch,loc,states,bits,vm]=data;
    assert.deepEqual(fetch,[169,a,73,b]);
    file.set(fetch.slice(0,2),16398);
    file.set(fetch.slice(2),j);
    cpu.set(file.subarray(16,16400),0x8000);
    cpu.set(file.subarray(-16384),0xc000);
    const pc=cpu.readUInt16LE(0xfffc);
    assert.equal(pc,0xbffe);
    assert.equal(cpu[pc],0xa9);
    assert.equal(cpu[pc+2],0x49);
    const x=cpu[pc+1], y=cpu[pc+3], v=x^y;
    assert.deepEqual(loc,[pc,16398,16399,j,j+1,x,y]);
    if(file[16400]!==0x49) linearMiss++;
    assert.equal(states.length,2);
    for(const c of [0,1]) {
      const p=flags(254+c,x), q=flags(p,v);
      assert.deepEqual(states[c],[[x,17,34,253,p,pc+2,1002],[v,17,34,253,q,pc+4,1004]]);
      if((0x42^y)!==v) stale++;
      if((q&254)!==q) dropCarry++;
      traces++;
    }
    assert.equal(data.length,a===128?5:3);
    if(a===128) {
      assert.deepEqual(bits,[false,false,false,true,false,...Array(v).fill(true),false]);
      assert.equal(vm,v);
      streams++;
    }
    blocks++;
  }
}
assert.equal((await input.next()).done,true);
assert.deepEqual([blocks,traces,streams,linearMiss,stale,dropCarry],
  [131072,262144,512,65536,261120,131072]);
console.log({blocks,traces,streams,linearMiss,stale,dropCarry});
```
