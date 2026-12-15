# NES reset LDA to WebAssembly · 2026-12-15

Can one precomputed addend replace a shift and flag operations while
preserving every packed register result? We predict a smaller module for every admitted
[reset load](RecompileNESLDA.md), with both forms matching the CPU oracle
for all 256 status bytes.

## Evidence checked 2026-12-15

- [W3C WebAssembly Core 1.0, binary integers](https://www.w3.org/TR/wasm-core-1/#integers)
  encodes uninterpreted integers using signed LEB128. Padding is legal
  within the width bound. For nonnegative constants the terminal has
  six payload bits, so the first two width transitions are 64 and 8192.
  Include padded alternatives when proving the minimum.
- [WABT main, binary reader](https://raw.githubusercontent.com/WebAssembly/wabt/main/src/binary-reader.cc#L868-L875)
  reads i32.const with ReadS32Leb128. Its
  [opcode table](https://raw.githubusercontent.com/WebAssembly/wabt/main/include/wabt/opcode.def#L136-L143)
  maps 71 hex to i32.and and 6A to i32.add, both binary. Use addition
  after masking. The fields do not overlap. These were source checks only.

## Contract and bounds

Call `Recompile.NES.compileResetLDA data pc` on an immutable owned image
and the current post-reset PC. Refuse on failed lift or PC mismatch.
Recheck after edits. The only export is `f(p:i32) → i32`. Supply P in
0..255. With A from the shared IntSum expression, set
K = 256A + 128⌊A/128⌋ + 2[A=0]. Return (P & 125) + K.
The high byte is A and the low byte is the updated status.
`compileResetLDA_correct` connects these bytes to the register step.
X/Y/SP stay unchanged, PC advances by two modulo 65536 and the model
charges two cycles outside the module. VM fuel and stack remain separate.

The Lean decoder compares every fixed byte and reads one nonnegative
signed literal of one to three bytes. Its five-operation interpreter
needs exactly two operand slots, excluding labels, parameter and call
frame. Less capacity returns none. There are no imports, memory or
trapping arithmetic. This is a restricted semantics with an assumed
mapping to Core instructions. It does not verify an engine.

For this fixed frame, P = 0 forces K since decoded values are below
2²⁰. `lda_check_iff` proves exact agreement at capacity two for
`LDAWasm.check` against the lift. `lda_wasm_minimum` and
`lda_wasm_size` give U = L = 42 bytes at A = 0, 43 at 1..31,
44 at 32..255. Gap zero even allowing padding in K. Other instruction
sequences, host latency, memory, energy and area remain open.

## Results and handoff

Lean 4.36.0 and Node v26.13.1 agreed at $BFFF across both PRG widths,
all immediates and all P, with $C001 and 1002 modeled cycles from 1000.
The independent oracle copies banks into CPU windows and combines flags
by OR. Both forms matched in 131,072 calls each. The shift baseline
omits zero flag constants. It used 24,454 bytes across 512 modules
versus 22,462 prepacked, with every module smaller. The baseline
comparison is empirical. No speed inference follows.

Node rejected all 512 truncations. Flipping the low bit of the literal
produced 512 valid modules with wrong results at P = 0, all refused by
the checker. At A = 32, shortening 80 C0 00 to 80 40 returned −8192.
This rules out unchecked reuse of the two-digit helper. Lean also
checked padding, length corruption, EA, $FFFF, header and size errors,
PC mismatch and insufficient slots.

Product can display a single validated register projection. Keep
browser integration, DMA, interrupts, whole-cartridge execution,
replacement and playability outside that claim. Next test composition
across a second instruction with a live accumulator and preserved carry.

## Offline replay

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileNESWasm
lake env lean -DwarningAsError=true src/AxiomLang/RecompileNESWasm.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileNESWasm.lean
lake env lean -DwarningAsError=true tests/RecompileNESWasm.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileNESWasm.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileNESWasm.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict';
import {createInterface} from 'node:readline';
const load = bytes => {
  const m = new WebAssembly.Module(bytes);
  assert.deepEqual(WebAssembly.Module.imports(m),[]);
  assert.deepEqual(WebAssembly.Module.exports(m),[{name:'f',kind:'function'}]);
  return new WebAssembly.Instance(m).exports.f;
};
let images=0, calls=0, shiftedBytes=0, packedBytes=0, wrong=0, truncated=0;
for await (const line of createInterface({input:process.stdin})) {
  const [size,h,vec,pair,j,fetch,b,ref,words]=JSON.parse(line);
  const banks=1+(images>>8), value=images&255;
  assert.deepEqual(h,[78,69,83,26,banks,...Array(11).fill(0)]);
  assert.deepEqual([size,vec,pair,j,fetch,words.length],
    [16+16384*banks,12+16384*banks,[255,191],banks===1?16:16400,[169,value],256]);
  const file=Buffer.alloc(size), cpu=Buffer.alloc(65536);
  file.set(h); file.set(pair,vec); file[16399]=fetch[0]; file[j]=fetch[1];
  cpu.set(file.subarray(16,16400),0x8000);
  cpu.set(file.subarray(-16384),0xc000);
  const pc=cpu.readUInt16LE(0xfffc), imm=cpu[pc+1];
  assert.deepEqual([cpu[pc],imm,pc+2],[169,value,0xc001]);
  const bytes=Buffer.from(b), f=load(bytes), shift=load(Buffer.from(ref));
  assert.equal(b.length,imm===0?42:imm<32?43:44);
  assert.ok(b.length<ref.length);
  packedBytes+=b.length; shiftedBytes+=ref.length;
  for(let p=0;p<256;p++) {
    const expected=(imm<<8)|(p&0x7d)|(imm&128)|(imm===0?2:0);
    assert.equal(words[p],expected);
    assert.equal(f(p),expected);
    assert.equal(shift(p),expected);
    calls++;
  }
  assert.equal(WebAssembly.validate(bytes.subarray(0,-1)),false);
  truncated++;
  const mutant=Buffer.from(bytes);
  mutant[39]^=1;
  assert.notEqual(load(mutant)(0),words[0]);
  wrong++;
  if (imm===32) {
    // Drop the third digit, terminate the second and repair both lengths.
    const short=Buffer.concat([bytes.subarray(0,40),Buffer.from([64,106,11])]);
    short[28]--; short[30]--;
    assert.equal(load(short)(0),-8192);
  }
  images++;
}
assert.deepEqual([images,calls,wrong,truncated],[512,131072,512,512]);
console.log({images,callsPerForm:calls,packedBytes,shiftedBytes,wrong,truncated});
```
