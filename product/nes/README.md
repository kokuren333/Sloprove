# Offline NES cartridge inspector

From a clean checkout, open `product/nes/index.html` directly in a modern
browser that allows local scripts and supports `Blob.arrayBuffer()`. Keep
`inspect.js`, `page.js` and `style.css` beside it. No server, install, build
or internet connection is needed.

1. Try **Complete**. Expect 24,592 bytes, PRG starting at 16 and CHR at
   16,400. **One byte short** should clear the table and report `truncated`.
   Both examples are generated in memory from the 16-byte hex header
   `4e45531a010100000000000000000000` and a zero-filled payload.
2. Choose an owned, uncompressed `.nes` file. Open **JSON report** to see
   the machine-readable result. The extension is only a picker hint.

The page requests at most **16 bytes** plus the file size, even for oversized
files. It makes no uploads, writes or calls into cartridge code. The report
omits filenames and payloads. Acceptance only describes the declared layout.
The remaining bytes may be unreadable, corrupt or unrelated to a game.

## Admission and refusal order

This strict iNES 1.0 subset can refuse valid cartridges. Byte indexes start
at zero. The first failing check determines the reason.

| Check | Refusal |
| --- | --- |
| File header read fails or returns a size inconsistent with the requested slice | `read_error` |
| Fewer than 16 bytes in the input | `truncated` |
| Bytes 0–3 differ from `4e 45 53 1a` | `bad_magic` |
| Byte 7 masked with `0x0c` equals `0x08` | `nes2` |
| Any other nonzero low nibble in byte 7, including VS or PlayChoice | `unsupported_flags` |
| Any nonzero byte at 8–15, including RAM or region extensions and historical tags | `extended_header` |
| Upper nibble of either byte 6 or 7 is nonzero | `unsupported_mapper` |
| Byte 6 has bit 2 or bit 3 set, checked in that order | `trainer` or `four_screen` |
| Byte 4 is outside 1–2 or byte 5 is outside 0–1, checked in that order | `unsupported_prg` or `unsupported_chr` |
| Size differs from 16 + 16,384 × byte 4 + 8,192 × byte 5 | `truncated` or `trailing_bytes` |

Accepted sizes range from 16,400 to 40,976 bytes in 8,192-byte steps.
No decompression, header recovery, trainer skipping or title stripping.

## Integration

Load only `inspect.js` as a classic script for browser globals, or use its
CommonJS exports in Node. Both entry points use the same layout checks.

- `inspectNES(bytes)` takes a complete same-realm `Uint8Array` view, including
  a Node Buffer. Other argument types throw `TypeError`.
- `await inspectNESFile(file)` takes a browser File or Blob. Use this route
  for a picker to avoid loading the payload.

The `nes-layout-v1` intermediate representation is a JSON-compatible object.
Check `schema` and `status` before reading the segments. For **Complete** it is

```json
{
  "schema": "nes-layout-v1",
  "status": "accepted",
  "input_bytes": 24592,
  "mapper": 0,
  "mirroring": "horizontal",
  "battery": false,
  "prg": {"offset": 16, "length": 16384},
  "chr": {"offset": 16400, "length": 8192}
}
```

Each range is `[offset, offset + length)` in file bytes. A zero-length CHR
range starts at EOF and declares no CHR ROM. Byte 6 bit 0 selects horizontal
(0) or vertical (1) mirroring. Bit 1 supplies the battery flag. Neither
physical RAM nor hardware behavior is inferred. Refusals contain only
`schema`, `status` (`refused`), `input_bytes` and `reason`.

A host can route NES selections to this interface independently of GB/GBC
execution. This code has no emulator, instruction IR or Lean proof.

## Offline regression

With Node 20+ at the repository root, run

```sh
node product/nes/smoke.js
```

The test builds its own fixtures, checks both APIs and drives the page
handlers with a small DOM stand-in. To check native file selection, repeat
the two examples in a browser, then select a known owned file and compare
the offsets with its declared bank counts.
