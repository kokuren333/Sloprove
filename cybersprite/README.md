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

## Recover indexed PNG from GBA JSON

Run this pipeline to reconstruct the star in memory and print its JSON again.

```sh
python3 -B cybersprite/export.py --demo |
  python3 -B cybersprite/export.py --json - --emit-png |
  python3 -B cybersprite/export.py --png -
```

Use `--json FILE` or `--json -` for this bridge's GBA output. By default
it prints compact JSON. Use `--html` for the same offline preview or
`--emit-png` for binary PNG on stdout. Pipe binary output to a reader or
redirect it to a new file. The optional `--gba-obj` check still applies.

- One UTF-8 object up to 32,768 bytes with exactly the seven
  [output fields](#output-contract), each once. Field order and JSON
  whitespace may vary. Use `"gba"`, integer bpp 4, integer transparent
  index 0 and integer dimensions from 8 to 128 in steps of 8.
- Both byte strings require contiguous lowercase hex pairs. Supply
  exactly width × height / 2 tile bytes (at most 8,192) and 1–16
  little-endian palette words with bit 15 clear. Both indices in
  each byte must fit the declared palette.
- Before output, the bridge rebuilds the indexed PNG and repacks it,
  checking the dimensions, target, tile bytes and every palette word.
  This preserves indices, unused and duplicate entries and transparent
  RGB. The rebuilt PNG uses stored DEFLATE, so original compression
  and JSON formatting can change.

JSON import covers only this bridge's 4bpp format. CyberSprite projects
and GB/GBC JSON are outside this adapter.

## Check a single GBA sprite

Add `--gba-obj` to require the whole image to fit one 4bpp hardware sprite
(OBJ). For example, with an indexed PNG on standard input, run
`python3 -B cybersprite/export.py --png - --gba-obj --html`.
The GBA preview always reports whether the dimensions fit, even when
exporting a sheet. The 24×24 demo works as a sheet and fails this check.

| Shape | Allowed width × height in pixels |
| --- | --- |
| Square | 8×8, 16×16, 32×32, 64×64 |
| Horizontal | 16×8, 32×8, 32×16, 64×32 |
| Vertical | 8×16, 8×32, 16×32, 32×64 |

Use **1D OBJ mapping** (DISPCNT bit 6 set) for the consecutive tile layout.
The largest object uses 64 tiles or 2,048 tile bytes. The check preserves
the JSON and packed bytes. It never pads, crops or splits the image.
It rejects `--target gbc`. The caller handles VRAM placement, palette bank
selection and OAM setup. All PNG and palette limits below still apply.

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
By default, any supported dimensions can be exported as a tile sheet.
There is no project, layer, animation, tilemap, OAM or ROM handling.
See [evidence and scope](EVIDENCE.md) for source checks and test coverage.
