# 2026-12-15 · SM83 immediate addition to unary Wasm

Can a two-byte ADD be lifted through the shared integer expression and
specialized without losing a flag, PC wrap or a CPU cycle? Hypothesis:
for all initial bytes, comparing the wrapped result with the immediate
recovers carry, including in the low nibble. Exactly 16 immediates permit
smaller modules than computing both carries in this template.

## Evidence checked 2026-12-15

- [gb-opcodes master, unprefixed C6](https://raw.githubusercontent.com/gbdev/gb-opcodes/master/Opcodes.json)
  specifies two bytes, eight cycles, A and n8, N cleared and Z/H/C
  computed. This table alone leaves the carry predicates open.
- [SameBoy master, add_a_d8 and ordinary fetch](https://raw.githubusercontent.com/LIJI32/SameBoy/master/Core/sm83_cpu.c)
  increments PC on opcode and immediate reads, checks zero after truncating
  and compares the original nibble and byte sums against 15 and 255.
  Use these thresholds for the specification. ADC consumes incoming carry
  and fails this contract.
- [binjgb 666cb0c, emulator.c](https://raw.githubusercontent.com/binji/binjgb/666cb0c8cd52b9a34fcea8f4b3ff00f26dcba447/src/emulator.c)
  dispatches C6 to ADD_N. READ_N advances new_pc and performs a timed read
  before ADD_FLAGS uses the old A. Speed switching changes cpu_tick.
  Keep fetch and peripheral time in the emulator. Eight CPU T-cycles
  cannot be substituted blindly for eight emulator timeline ticks.
- [WABT main, opcode.def](https://raw.githubusercontent.com/WebAssembly/wabt/main/include/wabt/opcode.def)
  confirms i32.eqz, lt_u, or and shl encodings. Use unsigned comparison on
  the masked result. These source checks give no hardware guarantee.

## Contract and proof

Recompile.SM83.stepAddImm takes exactly C6 x and the **pre-fetch** state.
step_iff covers all lists and input flags, A, PC and natural tick counts.
It observes A, ZNHC, PC + 2 modulo 65536 and eight additional CPU T-cycles
at ordinary instruction completion. Wrong opcode, truncation or any tail
refuses. No fallback is authorized. Bytes are supplied, with no claim about
memory, interrupts, HALT anomalies, DMA, other registers or intermediate
events.

The typed expression adds x to slot zero. run_bits proves the unwrapped
sum on AxiomVM with an integer byte, two stack slots and three steps or
more. Flags and truncation belong to the SM83 projection. VM fuel and
CPU cycles are independent. The VM controls exercise insufficient fuel,
stack overflow and a natural in slot zero.

valid_iff uses A = FF to force H for every nonzero low nibble of x and
C for every nonzero x. An omitted flag is always cleared. For x = 0 the
accumulator is unchanged but Z must be recomputed and N/H/C cleared.
For each x, choose_correct and minimum prove that the chosen plan is
correct and at least as compact as every correct plan in the four-way
comparison. Feasibility uses Lean AF semantics. emit_size counts the complete module including
lengths. recompile_iff identifies the exact emitted bytes. Wasm execution
and packing are checked by replay only.

## Replay and handoff

Lean 4.36.0 and Node v26.13.1. Owned pairs only. Each of 256 immediates
produced four independently byte-checked, validated modules. All 65,536
selected AF results and baseline results matched a bitwise ripple adder,
including FF + 01 → 00/B0 and 80 + 80 → 00/90 (A/F hex). Lean checked PC
FFFE → 0000 and ticks 19 → 27 throughout, plus separate boundary and six
refusal controls. Omitting both carries, H alone or C alone caused 47,040,
30,720 or 32,640 mismatches respectively. The smallest passing output
matched the selected bytes in every case. Summing standalone sizes gives
19,584 → 19,383 bytes. Only x = 0 saves 21 bytes and the other 15 multiples
of 16 save 12 each. No speed, memory, energy or general optimality claim.

Product can replay f(i32 A) → i32 AF for A in 0..255, A high, ZNHC in
bits 7..4 and low bits zero. A post-fetch hook must avoid a second PC
or time charge. No hook or browser was changed or tested. Report the byte
counts only for these templates. Next check ADC with both carry inputs
and an explicit hook contract before NES feasibility.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileSM83
lake env lean -DwarningAsError=true src/AxiomLang/RecompileSM83.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileSM83.lean
lake env lean -DwarningAsError=true tests/RecompileSM83.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileSM83.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileSM83.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n').map(s=>JSON.parse(s));
assert.equal(rows.length,256);
function oracle(a,x) {
  let r=0, carry=0, half=0;
  for (let i=0;i<8;i++) {
    const b=(a>>i)&1, d=(x>>i)&1;
    r |= (b^d^carry)<<i;
    carry = (b&d)|(b&carry)|(d&carry);
    if (i===3) half=carry;
  }
  return (r<<8)|((r===0)<<7)|(half<<5)|(carry<<4);
}
const hex = s => [...Buffer.from(s,'hex')];
function expected(x,p) {
  const n = x<64 ? [65,x] : [65,128|(x&127),x>>7];
  const code=[0,32,0,...n,...hex('6a41ff0171220041087420004541077472')];
  if (p&2) code.push(...hex('2000410f7141'),x&15,...hex('4941057472'));
  if (p&1) code.push(32,0,...n,...hex('4941047472'));
  code.push(11);
  return [...hex('0061736d0100000001060160017f017f03020100070501016600000a'),
    code.length+2,1,code.length,...code];
}
let baseline=0, chosen=0, reduced=0, pairs=0;
const invalid=[0,0,0,0], misses=[0,0,0,0];
for (const [x,[input,modules,out,results]] of rows.entries()) {
  assert.deepEqual(input,[198,x]);
  assert.equal(modules.length,4);
  assert.equal(results.length,256);
  const funcs=modules.map((m,p)=>{
    assert.deepEqual(m,expected(x,p));
    const b=Uint8Array.from(m);
    assert.ok(WebAssembly.validate(b));
    return new WebAssembly.Instance(new WebAssembly.Module(b)).exports.f;
  });
  const errors=[0,0,0,0];
  for (const [a,af] of results.entries()) {
    const target=oracle(a,x);
    assert.equal(af,target);
    funcs.forEach((f,p)=>{if (f(a)!==target) errors[p]++});
    pairs++;
  }
  errors.forEach((e,p)=>{invalid[p]+=+(e>0); misses[p]+=e});
  assert.equal(errors[3],0);
  const best=modules.filter((_,p)=>!errors[p]).sort((a,b)=>a.length-b.length)[0];
  assert.deepEqual(out,best);
  baseline+=modules[3].length;
  chosen+=out.length;
  reduced+=+(out.length<modules[3].length);
}
assert.deepEqual(invalid,[255,240,255,0]);
assert.equal(pairs,65536);
console.log({pairs,baseline,chosen,reduced,invalid,misses});
```
