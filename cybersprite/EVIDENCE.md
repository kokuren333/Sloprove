# Test all 32768 GBA RGB555 colors through indexed PNG and Web preview

2026-12-15 · Reviewed the preliminary comparison and rechecked these
primary sources before changing [the smoke suite](smoke.py).

- [CyberSprite 6c7417e, encode_png](https://github.com/kokuren333/CyberSprite/blob/6c7417e/src/cybersprite/formats/png.py#L41-L67)
  accepts a two-dimensional uint8 index grid with 1–256 palette entries
  covering every index. It writes type 3 at depth 8, preserves PLTE order,
  trims tRNS after the last nonopaque entry and emits filter-zero rows in
  one stored or level-9 zlib IDAT. Use synthetic indexed input so equal
  colors can retain distinct indices. The RGBA path loses that distinction.
- [Nintendo AGB Programming Manual v1.1, §§7.1–7.3, pp. 73–76](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=73)
  assigns 16 slots per 4bpp palette, with OBJ index zero transparent.
  Red occupies bits 0–4, green 5–9 and blue 10–14. Bit 15 is unused.
  This gives 32,768 color words. The bridge chooses bit replication for
  expansion to eight bits and preserves RGB even at index zero.
- [W3C PNG Third Edition, §§11.2.2 and 11.3.1.1](https://www.w3.org/TR/png-3/)
  defines ordered RGB triples and gives unlisted tRNS entries opaque alpha.
  Check the entire preview PLTE and one zero tRNS byte separately from the
  packed words. A transparent pixel alone cannot reveal its stored RGB.

## Design and results

Enumerate words by multiplying by the odd stride 0x0C41 modulo 32,768.
This visits every word once and varies all channels within each of 2,048
palettes. Derive expected little-endian bytes directly from each integer.
Generate PNG channels independently by base-32 division and expansion
with `8 * n + n // 4`. Each mirrored stripe tile uses all 16 slots.

Grayscale alone can hide a channel swap. In a temporary in-memory control,
both pack and decode swapped red and blue for colors with three distinct
nonzero channels. The previous palette boundary test passed. The new
test caught `43 04` in place of `41 0c` in the first palette.

`python3 -B cybersprite/smoke.py` exited 0 on Python 3.14.4. All nine
tests passed in 3.813 seconds wall time on this run. The eight baseline
tests also passed before edits.

- Recovered 32,768 distinct words from the HTML palette downloads with
  zero mismatches. All 2,048 packed palettes, 4bpp tiles, decoded RGB
  triples and index grids matched. Both downloads and the embedded PNG
  matched expectations, including chunk CRCs, transparency, a single
  complete zlib stream and all uncompressed scanlines.
- Both [README demos](README.md) passed again. The 24×24 GBA star
  produced 288 tile bytes and eight palette bytes. The GB/GBC page
  reported 144 tile bytes and contained three embedded assets.

Coverage is exhaustive over individual color words only. Each occurs in
one palette position. The sweep calls the Python preview directly and
inspects serialized assets. CLI tests use selected fixtures. No external
writer, real project, browser rendering or hardware was exercised.
No Lean proof or full verification gate ran here. The external committer
handles the gate.

**Research lane recommendation** — prove that for each word below 32768,
extracting three five-bit fields, replicating them to eight bits and
repacking yields the original word with bit 15 clear. Include the
little-endian byte split and reassembly. Keep PNG and HTML outside the
statement. No new production transform is needed for this test.

## Earlier indexed PNG bridge

2026-12-15 · The [contract](README.md) caps input at 32 KiB and dimensions
at 8–128 pixels in steps of eight. Preserve duplicate, unused and
transparent entries. Refuse quantization. Decode packed data by pixel
address before emitting JSON or HTML.

- [AGB manual §6.1.4](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=42)
  puts the first pixel in the low nibble. The 24×16 fixture began with
  `10 32 54 76`. All 256 GBA pixel pairs passed.
- [Game Boy Programming Manual, chapter 2](https://files.nekoblog.org/uploads/pdf/39999184-GameBoy-Programming-Manual.pdf#page=65)
  describes four CGB OBJ slots with three visible colors. DMG needs shade
  registers. [Pan Docs](https://raw.githubusercontent.com/gbdev/pandocs/master/src/Tile_Data.md)
  places the low plane first and the left pixel at bit 7. All 65,536 rows
  passed across 32 sheets. Maximum tile sizes were 8,192 bytes for GBA
  and 4,096 for GB/GBC.
- All 32 representable unused gray values survived and 224 were refused.
  Tests rejected excessive palettes, invalid dimensions, alpha, indices,
  CRCs and malformed or oversized streams. Stored and level-9 stripe
  fixtures produced identical HTML on each target. CLI oversize and
  alpha refusals exited 2 with empty stdout. The earlier research request
  covered nibble recovery for a pair and then an eight-pixel row.
