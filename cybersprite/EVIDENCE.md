# Restore indexed PNG from strict GBA tile JSON and check byte recovery

2026-12-15 · Reviewed the preliminary comparison, then checked these
primary sources before editing the [bridge](bridge.py).

- [CyberSprite 6c7417e, encode_png](https://github.com/kokuren333/CyberSprite/blob/6c7417e/src/cybersprite/formats/png.py#L41-L67)
  accepts 1–256 entries covering all indices in a 2D uint8 grid. It writes
  depth 8, type 3, ordered PLTE, trimmed tRNS and filter-zero rows in
  one stored or level-9 IDAT. Reuse the stored writer for reconstruction.
  Compressed bytes can differ. The JSON belongs to this bridge.
- [Nintendo AGB Programming Manual v1.1, §§7.1–7.3](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=73)
  assigns OBJ transparency to color zero and RGB to bits 0–14.
  [PNG Third Edition, §11.2.2 PLTE](https://www.w3.org/TR/png-3/#11PLTE)
  permits repeated and unused entries but forbids indices outside the
  declared table. Preserve even the RGB under alpha zero, enforce both
  nibbles against the actual entry count and require bit 15 clear for
  byte recovery. This last rule is a serialization choice.
- [Python 3.13 json decoder](https://docs.python.org/3.13/library/json.html#repeated-names-within-an-object)
  keeps only the last value for repeated keys by default. Use
  `object_pairs_hook` to reject duplicates before validating the seven
  fields, including integer types for the four numeric fields.

## Decision and local results

The original decoder produced the same star after appending a tile byte
or replacing palette word zero with `0x8000`, tested separately.
[JSON import](README.md#recover-indexed-png-from-gba-json) now checks
the 32 KiB input, schema and packed data before decoding. It repacks
the restored PNG and compares the entire tile record before output.
Reject masking, padding and deduplication because each can hide byte
changes even when displayed pixels agree.

`python3 -B cybersprite/smoke.py` exited 0 with 11 baseline tests
and 15 after the change.

- All 256 GBA sheet sizes passed PNG → JSON → PNG → JSON with identical
  compact JSON. Independent fixture bytes, PLTE, tRNS, scanlines, both
  preview downloads and the embedded PNG matched. All 16 palette lengths
  preserved every entry. Setting bit 15 in each position was refused.
- Rejected short and long tiles, out-of-range low and high nibbles,
  malformed palettes and hex, missing, repeated and extra keys, incorrect
  metadata and invalid documents. A 32,768-byte padded input passed.
  At 32,769 bytes the CLI exited 2 with empty stdout.
- The [sample pipeline](README.md#recover-indexed-png-from-gba-json)
  ran locally. The CLI recovered the exact stored star PNG, JSON and
  HTML. Import rejected GBC JSON and the 24×24 star in single-OBJ mode.

One synthetic pattern per size. Tests cover this adapter and serialized
assets only. No external writer, project import, browser, hardware, Lean
proof or full gate ran here. Verification before commit is external.

**Research lane recommendation** — prove that decoding then repacking
one little-endian RGB555 word recovers both bytes iff bit 15 is clear,
including palette slot zero. Pair this with the earlier address proof
request. No new production transform is needed.

## Earlier GBA sprite dimensions

2026-12-15 · [AGB manual §§6.3.2–6.3.3](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=61)
and [libgba](https://github.com/devkitPro/libgba/blob/master/include/gba_sprites.h)
agree on the twelve OBJ dimensions. `--gba-obj` assumes 1D mapping and
leaves sheets unchanged. Exactly 12 of 256 sizes passed and 244 failed.
64×64 used 2,048 tile bytes. The 32×8 stored and level-9 previews matched.
The earlier proof request covered the pixel to byte and nibble bijection
with the 2,048-byte OBJ bound.

## Earlier GBA color sweep

2026-12-15 · [AGB manual §§7.1–7.3](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=73)
places RGB in successive five-bit fields with transparent OBJ slot zero.
[PNG Third Edition](https://www.w3.org/TR/png-3/) gives missing tRNS
entries opaque alpha. An odd stride of 0x0C41 covered all 32,768 words
once across 2,048 palettes. Both downloads, all PLTE entries including
transparent RGB and the preview rows matched. A red/blue swap in both
directions escaped grayscale checks but failed the new test. The earlier
proof request covered bit replication, repacking and little-endian recovery.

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
