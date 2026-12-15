# 2026-12-15 · Exact mapper-zero file ranges

Can a local inspector determine both segments from just size and a header?
Hypothesis for the strict subset below: 16 observed bytes suffice, and
omitting any one on an accepted input permits a false acceptance.

## Evidence checked 2026-12-15

- [JSNES master, ROM.load and _loadINES1Header, lines 47–145](https://raw.githubusercontent.com/bfirsh/jsnes/master/src/rom.js)
  skips 16 bytes plus an optional 512-byte trainer and copies 16 KiB PRG
  banks and two 4 KiB units per CHR bank. The loops can break at EOF with
  zeros still in the typed arrays before setting valid. Adopt the units.
  Reject zero filling and mapper correction for dirty header tails.
- [FCEUX master, iNES loader, lines 860–918 and 983–997](https://raw.githubusercontent.com/TASEmulators/fceux/master/src/ines.cpp)
  distinguishes unrounded reads from power-of-two buffers filled with FF.
  Legacy zero PRG counts can mean 256 banks there. Use physical lengths,
  refuse zero PRG and require EOF even when the surplus is a single byte.
  These are source inspections. Neither loader was executed.
- [Certification with an NP Oracle, ITCS 2023, §5.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol251-itcs2023/LIPIcs.ITCS.2023.18.pdf#page=11)
  uses the need to cover every sensitive coordinate in a Boolean
  certificate. Adapted the witness to byte substitutions and fixed file
  size. The paper's bit bounds do not directly price browser reads.

## Contract

Only owned synthetic, uncompressed images. `inspectBytes` uses actual size.
For `inspect`, supply a consistent immutable byte view and size. The magic
is 4E 45 53 1A. Bytes 4 and 5 count PRG and CHR banks. Byte 6 allows only
mirroring and battery bits, byte 7 and bytes 8–15 must be zero. This
excludes trainers, four-screen, other mappers, NES 2.0 and extensions.
Use `admitLayout` alone only after these header checks.

| PRG | CHR | PRG interval | CHR interval | Short refusal | Long refusal |
|---|---|---|---|---|---|
| 1 | 0 | [16,16400) | [16400,16400) | 16399 | 16401 |
| 1 | 1 | [16,16400) | [16400,24592) | 24591 | 24593 |
| 2 | 0 | [16,32784) | [32784,32784) | 32783 | 32785 |
| 2 | 1 | [16,32784) | [32784,40976) | 40975 | 40977 |

`inspect_iff` covers acceptance and exact ranges for all inputs.
`segments` covers bounds and empty CHR. `slices` proves lossless ByteArray
partition, including the original header. For fixed known length, minimize
the number of in-file offsets listed to force the same answer for every
completion. `header_suffices` and `minimum` give U = L = 16 on every
accepted image. Replacing a missing header byte with FF forces refusal.
This counts certificate entries, excluding size, payload extraction,
physical I/O, latency, memory and energy. Refusals can cost less.

## Result and handoff

Lean 4.36.0 and Node v26.13.1 agreed on 4,129 rows, 23 accepted. The
table oracle lists all 16 allowed headers. Fixtures include four flag
values per layout, both length neighbors, last-byte edits, wrong counts
at matching lengths, a trainer, every short header and all 4,080
single-byte substitutions of the 1/0 zero-flag header at size 16,400.
Rows can repeat. A header-only baseline ignoring size falsely accepted
six undersized and four oversized files. Two undersized cases change a
bank count. A separate Lean check marked both sides of the PRG/CHR split.

Product revision `7cf877d` matched in 8,258 comparisons using Uint8Array
and Node Blob. Consume only the `nes-layout-v1` acceptance and offset/length
projection. Refuse failed or inconsistent reads before this model.
Diagnostics, flag reporting, JS, browser I/O and authenticity remain
outside the proof. No CPU execution, VM budget translation, CHR RAM
inference or playability claim. Next prove reset-vector fetch within PRG
under 16 KiB mirroring and 32 KiB linear mapping before lifting 6502 code.

## Offline replay

The last command runs the independent oracle. To repeat the additional
product comparison, append the path of the owned local
`product/nes/inspect.js` at that revision as its final argument.
The comparison checks the file digest first.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileNES
lake env lean -DwarningAsError=true src/AxiomLang/RecompileNES.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileNES.lean
lake env lean -DwarningAsError=true tests/RecompileNES.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileNES.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileNES.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';

let product;
if (process.argv[1]) {
  const file = resolve(process.argv[1]);
  assert.equal(createHash('sha256').update(readFileSync(file)).digest('hex'),
    '90bbb0eab101aa71028c2b711fea71aef6783faa7018a0ce74d6831966233893');
  product = createRequire(import.meta.url)(file);
}
const oracle = new Map();
for (const [banks,n,prg,chr] of [
  ['0100',16400,16384,0], ['0101',24592,16384,8192],
  ['0200',32784,32768,0], ['0201',40976,32768,8192]
]) {
  for (const f of ['00','01','02','03'])
    oracle.set('4e45531a'+banks+f+'00'.repeat(9), [n,[16,prg,n-chr,chr]]);
}
const lines = readFileSync(0,'utf8').trim().split('\n');
let accepted=0, short=0, long=0, comparisons=0;
for (const line of lines) {
  const [n,h,last,ranges] = JSON.parse(line);
  assert.equal(h.length, Math.min(n,16));
  const entry = oracle.get(Buffer.from(h).toString('hex'));
  const ok = entry?.[0] === n;
  if (ok) accepted++;
  if (entry && n < entry[0]) short++;
  if (entry && n > entry[0]) long++;
  assert.deepEqual(ranges, ok ? entry[1] : []);
  if (!product) continue;
  const bytes = new Uint8Array(n);
  bytes.set(h);
  if (n>16) bytes[n-1]=last;
  for (const r of [product.inspectNES(bytes),await product.inspectNESFile(new Blob([bytes]))]) {
    assert.equal(r.schema,'nes-layout-v1');
    assert.equal(r.input_bytes,n);
    assert.equal(r.status,ok ? 'accepted' : 'refused');
    if (ok) {
      assert.equal(r.mapper,0);
      assert.deepEqual([r.prg.offset,r.prg.length,r.chr.offset,r.chr.length],ranges);
    } else {
      assert.ok(!('prg' in r || 'chr' in r));
      if (entry) assert.equal(r.reason,n<entry[0] ? 'truncated' : 'trailing_bytes');
    }
    comparisons++;
  }
}
assert.deepEqual([lines.length,accepted,short,long,comparisons],
  [4129,23,6,4,product ? 8258 : 0]);
console.log({rows:lines.length,accepted,short,long,comparisons});
```
