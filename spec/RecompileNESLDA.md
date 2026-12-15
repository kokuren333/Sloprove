# NES immediate load at reset · 2026-12-15

Can a local inspector lift one two-byte instruction even across a PRG
mirror? Hypothesis for [strict mapper zero](RecompileNES.md) at $BFFF.
Both widths load the byte mapped at $C000 and finish at $C001 in two
instruction cycles. Reading the next physical byte fails for one bank.

## Evidence checked 2026-12-15

- [Py65 master, MPU.step, FlagsNZ, opLDA and inst_0xa9](https://raw.githubusercontent.com/mnaberez/py65/master/py65/devices/mpu6502.py)
  advances past opcode and immediate, assigns A, recomputes only N and Z
  and charges two cycles. Adopt this register projection, including
  preservation of uninterpreted status bits 4 and 5. It supplies no NES
  mapping guarantee.
- [JSNES master, Mapper0.loadPRGROM and loadRomBank](https://raw.githubusercontent.com/bfirsh/jsnes/master/src/mappers/mapper0.js)
  installs bank zero twice at $8000 and $C000 for one bank, otherwise
  banks zero and one. Translate each address independently. Keep strict
  count and length checks, including refusal of more than two banks.
- [DMA timing tests, 2026-10-05](https://6502.dbhq.uk/journal/2026-10-05-the-nes-plan/)
  report a stalled step including both transfer and instruction costs.
  Exclude stalls. A two-cycle local charge cannot establish elapsed
  machine time. Only source and report inspection here.

## Contract and handoff

For an immutable owned ByteArray call `Recompile.NES.liftResetLDA`. Require
a successful [reset](RecompileNESReset.md), opcode A9 and both reads in
PRG. At $FFFF the wrapped operand would be outside PRG, so refuse. At
$FFFE both bytes fit and the next PC is zero. Pass the resulting record
and a matching post-reset PC to `stepLDA`. Never trust a fabricated record
or reuse it after edits. Report PC, absolute offsets, immediate and a
modeled register step only. No reset initialization, interrupts, DMA,
bus traces, next instruction, browser I/O, execution of a cartridge,
runtime replacement or playability is established.

`liftResetLDA_iff` connects actual file reads to both windows.
`stepLDA_correct` covers all supplied registers, status and natural cycle
counts. Only the new accumulator goes through the shared typed IntSum
and VM. `lda_run_bits` uses one fuel and one stack slot. Zero fuel
exhausts and zero stack with fuel one traps. For the same integer,
`lda_vm_minimum` matches the v0 lower bound of immediate + 6 bits over
closed IntSum trees. No translation between VM fuel and NES cycles.

At fixed size with arbitrary completions, count byte positions listed to
force the exact successful lift, charging repeats. `lda_suffices` and
`lda_minimum` give U = L = the number of distinct header, vector and
instruction positions. The [reset minimum](RecompileNESReset.md) forces
its 18 positions, and varying an omitted fetch changes the opcode or
reported operand. At most 20 suffice. A constant 20 lower bound fails
at $FFFB where the operand is the vector low byte FB, giving 19.
Physical I/O, refusal minima, time, memory, energy and area remain unknown.

## Results and next step

Lean 4.36.0 and Node v26.13.1 agreed on 512 owned synthetic lifts at
$BFFF, their serialized VM programs and accumulator results. The oracle
copies banks into a CPU image and masks flags independently. Both
widths × 256 operands × 256 initial status bytes gave 131,072 matching
steps, with other inputs fixed. Opcode offset 16,399 led to operand
offset 16 or 16,400. For one bank the physical successor was missing
256 times. Zero filling produced 255 wrong answers. Lean also checked
a CHR decoy, vector overlap, PC wrap, mismatched PC, unsupported EA,
$7FFF and $FFFF entries, malformed headers and exact file length.
These checks use synthetic data only. Next compare an emitted Wasm
function returning packed A and P with this oracle before extending
the instruction set. Keep PC and cycle accounting explicit.

## Offline replay

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileNESLDA
lake env lean -DwarningAsError=true src/AxiomLang/RecompileNESLDA.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileNESLDA.lean
lake env lean -DwarningAsError=true tests/RecompileNESLDA.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileNESLDA.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileNESLDA.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict';
import {createInterface} from 'node:readline';
let lifts=0, steps=0, missing=0, zeroFillErrors=0;
for await (const line of createInterface({input:process.stdin})) {
  const [size,h,vec,pair,j,payload,lift,bits,a,rows]=JSON.parse(line);
  const p=1+(lifts>>8), v=lifts&255;
  assert.deepEqual(h,[78,69,83,26,p,0,0,0,0,0,0,0,0,0,0,0]);
  assert.deepEqual([size,vec,pair,j,payload],
    [16+16384*p,12+16384*p,[255,191],p===1?16:16400,[169,v]]);
  const file=Buffer.alloc(size), cpu=Buffer.alloc(65536);
  file.set(h); file.set(pair,vec); file[16399]=payload[0]; file[j]=payload[1];
  cpu.set(file.subarray(16,16400),0x8000);
  cpu.set(file.subarray(-16384),0xc000);
  const pc=cpu.readUInt16LE(0xfffc), imm=cpu[pc+1];
  assert.equal(cpu[pc],0xa9);
  assert.deepEqual(lift,[pc,16399,j,imm]);
  if (file[16400]===undefined) missing++;
  if ((file[16400]??0)!==imm) zeroFillErrors++;
  assert.deepEqual(bits,[false,false,false,true,false,...Array(imm).fill(true),false]);
  assert.equal(a,imm);
  assert.equal(rows.length,256);
  for(let s=0;s<256;s++) {
    const flags=(s&0x7d)|(imm&0x80)|(imm===0?2:0);
    assert.deepEqual(rows[s],[imm,17,34,253,flags,(pc+2)&65535,1002]);
    steps++;
  }
  lifts++;
}
assert.deepEqual([lifts,steps,missing,zeroFillErrors],[512,131072,256,255]);
console.log({lifts,steps,missing,zeroFillErrors});
```
