# Export exact indexed PNG tiles for GBA and GB GBC with offline preview

2026-12-15 · First increment. Reviewed the preliminary comparison and
independently checked the following primary sources before implementation.

- [CyberSprite 6c7417e, encode_png](https://github.com/kokuren333/CyberSprite/blob/6c7417e/src/cybersprite/formats/png.py#L41-L67)
  and [SPEC §6.6](https://github.com/kokuren333/CyberSprite/blob/6c7417e/docs/SPEC.md)
  agree on 8-bit type 3, the full ordered PLTE, tRNS through the last
  nonopaque entry, filter 0 and one IDAT. The writer supports stored blocks
  and zlib level 9. Compare decoded samples across compression modes.
  Its RGBA path cannot preserve distinct indices with equal colors.
- [Nintendo AGB Programming Manual §§6.1.4, 7.1–7.3](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=42)
  shows 8 rows of four bytes with the first dot in bits 0–3. OBJ slot
  zero is transparent. Red starts at bit 0, green at 5 and blue at 10.
  This limits one bank to 15 visible colors, despite PNG allowing 256.
- [W3C PNG Third Edition §§11.2.2, 11.3.1.1](https://www.w3.org/TR/2025/REC-png-3-20250624/)
  assigns opaque alpha to missing tRNS entries. Together with writer
  trimming and OBJ transparency this yields exactly one zero byte in tRNS.
- [Nintendo Game Boy Programming Manual, chapter 2](https://files.nekoblog.org/uploads/pdf/39999184-GameBoy-Programming-Manual.pdf#page=65)
  describes four CGB slots with three visible OBJ colors and five bits per
  channel. DMG uses shade registers. [Pan Docs tile layout](https://raw.githubusercontent.com/gbdev/pandocs/master/src/Tile_Data.md)
  specifies paired bytes per row, low plane first and bit 7 at left.
  Share the index grid but change the packing and enforce four entries.
  The color palette accompanying these tiles targets CGB only.

## Choice and result

Keep ordered PLTE entries, including duplicates, unused slots and RGB under
alpha zero. Reject quantization because even an unused channel can change
on conversion to five bits. Require exact re-expansion by bit replication.
Read back the packed bytes by pixel address before emitting JSON or HTML.
The [contract and demo](README.md) specify the 32 KiB input cap and the
8–128 pixel, tile-aligned dimensions.

`python3 -B cybersprite/smoke.py` exited 0 on Python 3.14.4. All eight
tests passed using original geometry and synthetic PNGs.

- A 24×16 sheet produced six 32-byte tiles, starting with `10 32 54 76`.
  All 256 GBA pixel pairs and all 65,536 GB/GBC rows matched expected
  bytes. The latter used 32 sheets of 128×128 pixels. Maximum tile data
  was 8,192 bytes for GBA and 4,096 for GB/GBC.
- All 32 replicated channel values survived in an unused gray entry.
  The other 224 were refused. Tests also rejected 17 and 5 entries on the
  respective targets, bad dimensions, partial alpha, absent tRNS,
  out-of-range indices, bad CRCs and invalid or oversized streams.
- For both targets, CLI stripe fixtures produced identical HTML across
  stored and level-9 compression. Decoded embedded PNG scanlines, palette,
  transparency and both download payloads matched independent expectations.
  Oversize input and bad alpha exited 2 with empty stdout.
- Ran both README demo commands. The star used 288 GBA or 144 GB/GBC tile
  bytes and eight palette bytes. The HTML contained three embedded assets.
  Passing the README as a PNG file exited 2 with a signature error.

The pinned writer was inspected as public source only. No external code or
real CyberSprite export was run. HTML checks cover the assets, with no
browser rendering, physical display or hardware test. No Lean proof or
full verification gate was run. The gate remains with the external committer.

**Research lane recommendation** — independently prove that extracting
the low and high nibbles of a packed pair of four-bit indices recovers
both indices, then use that lemma for an eight-pixel row. Keep the PNG
reader, launcher and browser outside the theorem.
