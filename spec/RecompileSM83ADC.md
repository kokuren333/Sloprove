# 2026-12-15 · Carry-aware SM83 ADC to binary Wasm

Can a signed literal shrink ADC A,n8 while preserving both carries and
charging the instruction once? Hypothesis: only the accumulator offset
may be replaced freely by a congruent integer. Keeping the flag thresholds
wide should save one byte for each x in C0..FF and keep all AF words exact.

## Evidence checked 2026-12-15

- [gb-opcodes master, unprefixed CE](https://raw.githubusercontent.com/gbdev/gb-opcodes/master/Opcodes.json)
  gives two bytes, eight cycles, N cleared and computed Z/H/C. It leaves
  carry arithmetic unspecified. CB CE is outside this decoder.
- [SameBoy master, adc_a_d8](https://raw.githubusercontent.com/LIJI32/SameBoy/master/Core/sm83_cpu.c)
  increments PC on the immediate read and takes carry from old AF. Zero
  follows truncation while H and C use full nibble and byte sums including
  carry. Adopted these thresholds for the specification.
- [binjgb 666cb0c, ADC_N and READ_N](https://raw.githubusercontent.com/binji/binjgb/666cb0c8cd52b9a34fcea8f4b3ff00f26dcba447/src/emulator.c)
  advances new_pc and does a timed read before saving FC, updating flags
  and writing A. This rules out charging a full step in an arithmetic
  hook. The model's CPU cycles do not specify emulator timeline units.
- [WABT main, signed LEB writer](https://raw.githubusercontent.com/WebAssembly/wabt/main/src/leb128.cc)
  checks the sign bit of each seven-bit group against the remaining sign
  extension. Thus −64 fits one byte while +192 needs two. Used this rule
  for the independent encoder. These implementation checks establish
  neither hardware nor engine correctness.

## Contract and cost

Only owned pairs CE x enter the lift. For any input AF, 16-bit PC and
natural T-cycle count, step_iff gives exact refusal or the ordinary
pre-fetch step with PC + 2 modulo 65536 and eight added cycles. post_fetch
preserves any already-accounted PC and time while replacing AF alone.
The shared typed expression computes A + carry + x on integers.
execute and run_bits check the compiled order, two stack slots and five
VM instructions with arbitrary spare fuel. The VM returns the wide sum,
not the flags. Carry is an integer bit supplied by the caller.

For wrapped byte r, compare r against x + carry and r mod 16 against
(x mod 16) + carry, both strictly unsigned. Equality does not carry.
The thresholds can reach 256 and 16. With x = FF and carry set, folding
the byte first loses both flags even though A is unchanged.

For fixed x vary only the accumulator offset k in −8192..8191. valid_iff
proves equivalence precisely for k mod 256 = x. Testing A = carry = 0
forces this residue. add32_exact excludes overflow in the modeled additions.
For b(0) = 0, b(nonzero signed seven-bit) = 3 and b(other) = 4,
emit_size gives 76 + b(k) + b(x mod 16) + b(x) complete module bytes.
Zero offsets omit the addition. minimum and savings prove the signed byte
choice minimizes this cost and identify the exact gain over k = x.
frame_fits bounds the single-byte lengths. Other instruction sequences,
packing and target execution are outside the optimality proof.

## Replay and handoff

Lean 4.36.0 and Node v26.13.1. The 256 unsigned and 256 signed outputs
matched independently constructed bytes and validated. All 131,072 AF
words per version and the Lean observations matched a ripple adder.
The Lean replay checked PC FFFE → 0000 and ticks 19 → 27, plus a separate
FFFF wrap, six invalid lists, one fewer stack slot, one fewer VM step and
a natural carry trap. Calling with zero carry failed 65,536 times.
Folding into the immediate failed 4,096 times despite identical A.
Summed standalone sizes were 22,090 and 22,026 bytes. Exactly 64 shrank.

Product can call f(i32 A, i32 carry) → i32 AF only with A in 0..255 and
carry in 0..1 from the original flags. Check these preconditions at the
caller. The output holds A in bits 15..8 and ZNHC in 7..4, low bits zero.
Use the arithmetic hook after both ordinary fetches. No runtime switch
is authorized. Fetch, mapping, HALT anomalies, interrupts, peripheral
timing and browser integration remain unchecked. Report standalone bytes
and differential coverage only. No speed or whole-ROM claim. Next assess
NES 6502 feasibility starting with exact mapper-zero layout admission.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileSM83ADC
lake env lean -DwarningAsError=true src/AxiomLang/RecompileSM83ADC.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileSM83ADC.lean
lake env lean -DwarningAsError=true tests/RecompileSM83ADC.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileSM83ADC.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileSM83ADC.md | sed '1d;$d')"
~~~

## Independent replay

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n').map(s=>JSON.parse(s));
assert.equal(rows.length,256);
function ripple(a,x,c) {
  let r=0, h=0;
  for (let i=0;i<8;i++) {
    const u=(a>>i)&1, v=(x>>i)&1;
    r |= (u^v^c)<<i;
    c = (u&v)|(u&c)|(v&c);
    if (i===3) h=c;
  }
  return (r<<8)|((r===0)<<7)|(h<<5)|(c<<4);
}
const hex = s => [...Buffer.from(s,'hex')];
function bump(n) {
  if (!n) return [];
  const code=[65];
  for (;;) {
    const b=n&127;
    n >>= 7;
    if (n===((b&64)?-1:0)) return [...code,b,106];
    code.push(b|128);
  }
}
function check(bytes,x,k) {
  const ops=[0,32,0,32,1,106,...bump(k),
    ...hex('41ff01712200410874200045410774722000410f712001'),...bump(x&15),
    ...hex('494105747220002001'),...bump(x),...hex('49410474720b')];
  assert.deepEqual(bytes,[...hex('0061736d0100000001070160027f7f017f03020100070501016600000a'),
    ops.length+2,1,ops.length,...ops]);
  const b=Uint8Array.from(bytes);
  assert.ok(WebAssembly.validate(b));
  return new WebAssembly.Instance(new WebAssembly.Module(b)).exports.f;
}
let baseline=0, chosen=0, smaller=0, cases=0, dropped=0, wrapped=0;
const functions=rows.map(([input,base,out,results],x)=>{
  assert.deepEqual(input,[206,x]);
  assert.equal(results.length,512);
  const direct=check(base,x,x), selected=check(out,x,(x<<24)>>24);
  assert.equal(base.length-out.length,Number(x>=192));
  baseline+=base.length;
  chosen+=out.length;
  smaller+=Number(out.length<base.length);
  return {direct,selected,results};
});
for (const [x,{direct,selected,results}] of functions.entries()) {
  for (const [i,af] of results.entries()) {
    const a=i>>1, c=i&1, goal=ripple(a,x,c);
    assert.equal(af,goal);
    assert.equal(direct(a,c),goal);
    assert.equal(selected(a,c),goal);
    dropped+=Number(selected(a,0)!==goal);
    const folded=functions[(x+c)&255].selected(a,0);
    assert.equal(folded>>8,goal>>8);
    wrapped+=Number(folded!==goal);
    cases++;
  }
}
assert.deepEqual([cases,dropped,wrapped],[131072,65536,4096]);
console.log({cases,baseline,chosen,smaller,dropped,wrapped});
```
