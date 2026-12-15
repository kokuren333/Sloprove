# Mapper-zero reset entry · 2026-12-15

Can a local inspector translate the initial program counter without
materializing a CPU image? Hypothesis for the [strict layout](RecompileNES.md)
at known size and arbitrary payload: 18 file bytes determine every
accepted (PC, absolute offset) pair and no shorter certificate suffices.

## Evidence checked 2026-12-15

- [JSNES master, mapper0.js, lines 372–382 and 406–417](https://raw.githubusercontent.com/bfirsh/jsnes/master/src/mappers/mapper0.js)
  installs 16,384-byte banks at $8000 and $C000. The upper copy repeats
  bank zero for one bank and uses bank one for more. Use this two-window
  behavior for one or two banks only. Direct indexing avoids the two
  copies. Reject larger counts before translation. Mapper number alone
  does not establish geometry, as the [NROM-368 variant](https://www.nesdev.org/wiki/NROM)
  illustrates.
- [FCEUX master, x6502.cpp, lines 563–570 and 655–660](https://raw.githubusercontent.com/TASEmulators/fceux/master/src/x6502.cpp)
  reads $FFFC for the low byte and $FFFD shifted by eight for the high
  byte on reset and in its vector query. Adopt that byte order. Its memory
  callbacks are outside our immutable file model. Neither emulator ran.

## Contract and bounds

Use `Recompile.NES.resetEntry` with an owned synthetic ByteArray up to
40,976 bytes for accepted files. The size and view must agree throughout
a call to `reset`. Require strict admission before using `prgOffset` on a
layout. The helper checks only PRG geometry and CPU range. For $8000
through $FFFF it returns 16 + ((address − 32768) mod PRG length).
`windows` proves this agrees with the two-window specification.
`vector_offsets` places the two reads at PRG stop minus four and three.
`reset_accepts` characterizes success exactly by admission and an in-range
little-endian PC. `resetEntry_iff` also identifies its absolute file
offset and proves it lies within PRG. `chr_independent` covers arbitrary
CHR substitutions at fixed size, including when the PC is refused.

At fixed known size, count in-file offsets listed to force the same
answer for all completions, counting repeats. On each success,
`reset_suffices` gives U = 18. For L = 18, `reset_minimum` uses the
unique admitted layout at that size to reuse the 16-byte header lower
bound. Fixing the PC fixes both vector bytes, even when two PCs alias.
Each missing vector byte admits a differing completion. Gap zero for
this certificate metric only. Refusal minima, physical I/O, time,
memory, energy and area remain unknown.

## Differential result and handoff

Lean 4.36.0 and Node v26.13.1 agreed for all 65,536 addresses per PRG
size against explicit window tables, with -1 marking refusal in transit.
Ignoring mirroring gave 16,384 errors. Four layouts × 13 reset cases
gave 28 matches on accepted pairs and 24 matching refusals. Controls
include $7FFF, $8000, $FFFF, both sides of $C000, one-byte size errors,
trainer flag and mapper one. The CHR decoy FF 7F fooled EOF-relative
decoding on all 14 accepted images with CHR. For 34 C1 at offsets
16,396 and 32,780, expect $C134 at file offsets 324 and 16,708,
respectively, with or without CHR.

Product can request the two vector bytes after header admission and
display both coordinates. Refuse missing or inconsistent reads. Report
only an in-range entry byte. The tests and proofs do not cover browser
I/O, execution, reset timing, hardware fidelity, VM budgets or playability.
Next lift a two-byte 6502 immediate load with independently mapped
operand fetch, including $BFFF and refusal on wrap from $FFFF.

## Offline replay

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileNESReset
lake env lean -DwarningAsError=true src/AxiomLang/RecompileNESReset.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileNESReset.lean
lake env lean -DwarningAsError=true tests/RecompileNESReset.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileNESReset.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileNESReset.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const lines = readFileSync(0,'utf8').trim().split('\n');
let row=0, addresses=0, linearErrors=0, resets=0, accepted=0, eofErrors=0;
const next = () => JSON.parse(lines[row++]);
for (const p of [1,2]) {
  const map = new Int32Array(65536).fill(-1);
  for (let i=0; i<16384; ++i) {
    map[0x8000+i] = 16+i;
    map[0xc000+i] = (p===1 ? 16 : 16400)+i;
  }
  for (let page=0; page<256; ++page) {
    const [banks,id,out] = next();
    assert.deepEqual([banks,id,out.length],[p,page,256]);
    for (let j=0; j<256; ++j) {
      const a=page*256+j;
      assert.equal(out[j],map[a]);
      if (a>=32768 && 16+a-32768!==map[a]) linearErrors++;
      addresses++;
    }
  }
  for (const c of [0,1]) {
    const size = (p===1 ? 16400 : 32784) + 8192*c;
    const pcs = [0,32767,32768,33076,49151,49152,49460,65532,65535];
    for (let i=0; i<13; ++i) {
      const [n,h,v,vec,decoy,out] = next();
      assert.equal(n,size+(i===9 ? -1 : i===10 ? 1 : 0));
      assert.deepEqual(h,[78,69,83,26,p,c,i===11 ? 4 : i===12 ? 16 : 0,
        0,0,0,0,0,0,0,0,0]);
      assert.equal(v,map[0xfffc]);
      assert.deepEqual(decoy,c ? [255,127] : []);
      const file=Buffer.alloc(n);
      file.set(h); file.set(vec,v);
      if (c) file.set(decoy,v+8192);
      const pc=Buffer.from([file[map[0xfffc]],file[map[0xfffd]]]).readUInt16LE();
      assert.equal(pc,pcs[i] ?? 49460);
      const ok=n===size && h[6]===0 && map[pc]!==-1;
      assert.deepEqual(out,ok ? [pc,map[pc]] : []);
      resets++;
      if (ok) {
        accepted++;
        if (file.readUInt16LE(n-4)!==pc) eofErrors++;
      }
    }
  }
}
assert.equal(row,lines.length);
assert.deepEqual([addresses,linearErrors,resets,accepted,eofErrors],
  [131072,16384,52,28,14]);
console.log({addresses,linearErrors,resets,accepted,eofErrors});
```
