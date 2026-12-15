# Indexed PNG to handheld tiles

Run from the repository root with Python 3 and its standard library.

```sh
python3 -B cybersprite/smoke.py
python3 -B cybersprite/export.py --demo
python3 -B cybersprite/export.py --demo --target gbc --html
```

The second command prints JSON for a 24×24 four-point star. The third
prints an offline Web page for the same nine tiles. Save its stdout as
a new HTML file and open it locally. The checkerboard marks transparency.
**Save tiles** and **Save palette** use the packed bytes. The displayed
PNG comes from decoding those bytes. No script or network is needed.

Replace `--demo` with `--png FILE` or `--png -` for standard input.
Use `--target gba` (default) or `--target gbc` for either output format.
Invalid input exits 2 with a diagnostic on stderr and no stdout.

## Input contract

The boundary is a single flattened image from the indexed PNG writer
at [CyberSprite 6c7417e](https://github.com/kokuren333/CyberSprite/blob/6c7417e/src/cybersprite/formats/png.py).
Any producer meeting the same subset can be used. Exactness starts at
the PNG. Avoid nearest-color flattening before export.

- At most 32,768 input bytes. Width and height independently range from
  8 to 128 pixels in steps of 8. At most 256 tiles.
- PNG signature, then exactly IHDR, PLTE, tRNS, IDAT and empty IEND with
  valid CRCs. Depth 8, type 3, methods 0, no interlace. IDAT contains
  one complete zlib stream (including stored DEFLATE), filter 0 on each
  row. The decoder requests at most 16,513 inflated bytes including a
  one-byte overrun check. It checks structure, not encoder provenance.
- One ordered palette. Every pixel must reference an entry. The trimmed
  tRNS payload must be a single zero byte. All other entries are opaque.
- For each 8-bit channel `c`, set `v = c >> 3` and require
  `c == ((v << 3) | (v >> 2))`. This also applies to transparent RGB,
  duplicate colors and unused entries. No rounding or index remapping.

## Output contract

| Target | Entries | Bytes per tile | Encoding of one row |
| --- | ---: | ---: | --- |
| gba | 1–16 | 32 | Four bytes, left pixel in each low nibble |
| gbc | 1–4 | 16 | Low then high bitplane, left pixel at bit 7 |

JSON records `target`, `bpp`, pixel `width` and `height`, and
`transparent_index` (0). Read `tiles` and `palette_rgb555le` with
`bytes.fromhex`. Each 8×8 tile is contiguous, rows top to bottom.
Tiles run left to right, then down. The palette contains one unpadded
little-endian word per PLTE entry, `red | green << 5 | blue << 10`
in five-bit channels. Its length preserves the original entry count.

The 2bpp data works as GB or GBC tile indices. The RGB palette is for
GBC sprites. Original GB hardware needs separate shade assignments.
The preview uses expanded RGB values without simulating a display.
Sheet dimensions describe storage, with no single-sprite fit guarantee.
There is no project, layer, animation, tilemap, OAM or ROM handling.
See [evidence and scope](EVIDENCE.md) for source checks and test coverage.
