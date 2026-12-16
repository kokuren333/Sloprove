"""Run from the repository root with python3 -B cybersprite/smoke.py."""

from base64 import b64decode
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import unittest
from unittest.mock import patch
import zlib

import bridge
import export
from bench import replay, stockfish, supertuxkart, watris
from rv64 import boot
from rv64 import compare as rv
from rv64 import footprint
from rv64 import mcu
from rv64 import predicate
from rv64 import retention
from rv64 import rolling


# Transparent white, red, green and blue. Preserve the RGB under alpha zero.
RGB = bytes.fromhex("ffffff ff0000 00ff00 0000ff")
WORDS = bytes.fromhex("ff7f 1f00 e003 007c")
STRIPES = bytes(range(4)) * 16


def chunk(tag, body):
    return (len(body).to_bytes(4, "big") + tag + body
            + zlib.crc32(tag + body).to_bytes(4, "big"))


def fixture(pixels=STRIPES, rgb=RGB, width=8, height=8, alpha=b"\0",
            mode=3, level=9, stream=None, filter_byte=0):
    header = struct.pack(">IIBBBBB", width, height, 8, mode, 0, 0, 0)
    if stream is None:
        rows = [pixels[i:i + width] for i in range(0, len(pixels), width)]
        stream = zlib.compress(b"".join(bytes([filter_byte]) + row for row in rows), level)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", header) + chunk(b"PLTE", rgb)
            + (chunk(b"tRNS", alpha) if alpha is not None else b"")
            + chunk(b"IDAT", stream) + chunk(b"IEND", b""))


def gba_pattern(width, height):
    # Work backwards from 1D byte offsets. Each tile starts with its own
    # number, then slopes differently across pairs and down rows.
    data = bytearray(width * height // 2)
    pixels = bytearray(width * height)
    for offset in range(len(data)):
        tile, within = divmod(offset, 32)
        row, pair = divmod(within, 4)
        data[offset] = (tile + 17 * row + 35 * pair) % 256
        top, left = divmod(tile, width // 8)
        i = (8 * top + row) * width + 8 * left + 2 * pair
        pixels[i + 1], pixels[i] = divmod(data[offset], 16)
    return bytes(pixels), bytes(data)


class Assets(HTMLParser):
    def __init__(self, page):
        super().__init__()
        self.files = {}
        self.feed(page)
        self.close()

    def handle_starttag(self, tag, attrs):
        fields = dict(attrs)
        if tag in ("img", "a"):
            key = fields.get("download", "image")
            url = fields["src" if tag == "img" else "href"]
            self.files[key] = b64decode(url.split(";base64,")[1], validate=True)


def launch(*args, data=b""):
    script = Path(__file__).with_name("export.py")
    return subprocess.run([sys.executable, "-B", str(script), *args], input=data,
                          capture_output=True, timeout=10)


class Checks(unittest.TestCase):
    def test_gba_tile_order_and_nibbles(self):
        # Six different tiles. Concatenate their rows horizontally in the PNG.
        rows = [bytes(range(8)), bytes(range(8, 16)), bytes(reversed(range(8))),
                bytes([5, 10]) * 4, bytes([15]) * 8, bytes(8)]
        pixels = b"".join(rows[:3]) * 8 + b"".join(rows[3:]) * 8
        expected = b"".join(bytes.fromhex(row) * 8 for row in (
            "10325476", "98badcfe", "67452301", "a5a5a5a5", "ffffffff", "00000000"))
        for level in (0, 9):
            packed = bridge.convert(fixture(pixels, RGB * 4, 24, 16, level=level))
            self.assertEqual(packed, bridge.Tiles("gba", 24, 16, WORDS * 4, expected))
            self.assertEqual(bridge.decode(packed), bridge.Image(24, 16, RGB * 4, pixels))

    def test_all_gba_pairs(self):
        pixels = bytes(n for pair in range(256) for n in (pair % 16, pair // 16))
        packed = bridge.convert(fixture(pixels, RGB * 4, 8, 64))
        self.assertEqual(packed.data, bytes(range(256)))

    def test_all_gba_obj_dimensions(self):
        heights = {8: (8, 16, 32), 16: (8, 16, 32),
                   32: (8, 16, 32, 64), 64: (32, 64)}
        accepted = refused = 0
        for w in range(8, 129, 8):
            for h in range(8, 129, 8):
                with self.subTest(width=w, height=h):
                    pixels, data = gba_pattern(w, h)
                    png = fixture(pixels, RGB * 4, w, h)
                    sheet = bridge.convert(png)
                    self.assertEqual(sheet, bridge.Tiles("gba", w, h, WORDS * 4, data))
                    self.assertEqual(bridge.decode(sheet), bridge.Image(w, h, RGB * 4, pixels))
                    if h not in heights.get(w, ()):
                        with self.assertRaisesRegex(ValueError, f"{w}x{h} cannot fit"):
                            bridge.convert(png, gba_obj=True)
                        refused += 1
                        continue

                    obj = bridge.convert(png, gba_obj=True)
                    self.assertEqual(obj, sheet)
                    page = export.preview(obj)
                    self.assertIn("Fits one GBA OBJ with 1D tile mapping", page)
                    files = Assets(page).files
                    self.assertEqual(files["tiles.4bpp"], data)
                    self.assertEqual(files["gba.pal"], WORDS * 4)
                    self.assert_preview_png(files["image"], pixels, RGB * 4, w, h)
                    accepted += 1
        self.assertEqual((accepted, refused), (12, 244))

    def test_gba_json_all_sheet_sizes(self):
        for w in range(8, 129, 8):
            for h in range(8, 129, 8):
                with self.subTest(width=w, height=h):
                    pixels, data = gba_pattern(w, h)
                    source = bridge.convert(fixture(pixels, RGB * 4, w, h))
                    document = export.portable(source).encode()
                    restored, png = bridge.restore_gba(document)
                    self.assertEqual(restored, bridge.Tiles("gba", w, h, WORDS * 4, data))
                    self.assert_preview_png(png, pixels, RGB * 4, w, h)
                    self.assertEqual(export.portable(bridge.convert(png)).encode(), document)
                    page = export.preview(restored)
                    self.assertEqual(page, export.preview(source))
                    self.assertEqual(Assets(page).files, {
                        "image": png, "tiles.4bpp": data, "gba.pal": WORDS * 4,
                    })

    def test_gba_json_palette_lengths(self):
        for count in range(1, 17):
            # Only index zero is used. Keep transparent white and every unused duplicate.
            rgb = (RGB * 4)[:3 * count]
            expected = (WORDS * 4)[:2 * count]
            source = bridge.convert(fixture(bytes(64), rgb))
            document = json.dumps(json.loads(export.portable(source)), sort_keys=True, indent=2)
            tiles, png = bridge.restore_gba(document.encode(), gba_obj=True)
            self.assertEqual(tiles.palette, expected)
            self.assert_preview_png(png, bytes(64), rgb)
            bad = json.loads(document)
            bad["palette_rgb555le"] = (expected[:-1] + bytes([expected[-1] | 128])).hex()
            with self.subTest(word=count - 1), self.assertRaisesRegex(ValueError, "bit 15"):
                bridge.restore_gba(json.dumps(bad).encode())

    def test_gba_json_refusals(self):
        document = export.portable(bridge.convert(fixture())).encode()
        fields = json.loads(document)
        data = fields["tiles"]
        palette = fields["palette_rgb555le"]
        for key, value, reason in [
            ("target", "gbc", "target"), ("bpp", 2, "bpp"), ("bpp", 4.0, "bpp"),
            ("transparent_index", False, "transparent_index"),
            ("transparent_index", 1, "transparent_index"),
            ("width", 8.0, "dimensions"), ("height", "8", "dimensions"),
            ("width", 0, "dimensions"), ("width", 136, "dimensions"),
            ("height", 9, "dimensions"), ("height", 16, "64 tile bytes"),
            ("tiles", data[:-2], "32 tile bytes"), ("tiles", data + "00", "32 tile bytes"),
            ("tiles", "04" + data[2:], "index"), ("tiles", data[:-2] + "40", "index"),
            ("tiles", data[:-1], "hex"), ("tiles", data + "  ", "hex"),
            ("tiles", "zz" + data[2:], "hex"), ("tiles", [], "hex"),
            ("palette_rgb555le", "", "hex"), ("palette_rgb555le", palette.upper(), "hex"),
            ("palette_rgb555le", palette[:-2], "words"),
            ("palette_rgb555le", palette * 4 + "0000", "words"),
            ("palette_rgb555le", "0080" + palette[4:], "bit 15"),
            ("palette_rgb555le", palette[:-4], "index"), ("extra", 0, "fields"),
        ]:
            with self.subTest(key=key, value=value), self.assertRaisesRegex(ValueError, reason):
                bridge.restore_gba(json.dumps({**fields, key: value}).encode())
        for key in fields:
            with self.subTest(missing=key), self.assertRaisesRegex(ValueError, "fields"):
                partial = {k: v for k, v in fields.items() if k != key}
                bridge.restore_gba(json.dumps(partial).encode())
        for bad in (b'{"bpp":2,' + document[1:], b"[]", document + b"{}", b"\xff",
                    b"[" * 4000 + b"]" * 4000, document.ljust(32769)):
            with self.subTest(prefix=bad[:20]), self.assertRaises(ValueError):
                bridge.restore_gba(bad)
        self.assertEqual(bridge.restore_gba(document.ljust(32768))[0], bridge.convert(fixture()))

    def test_gba_json_cli(self):
        document = launch("--demo").stdout
        args = ("--json", "-")
        restored = launch(*args, "--emit-png", data=document)
        self.assertEqual(restored.returncode, 0, restored.stderr)
        self.assertEqual(restored.stdout, export.demo())
        self.assertEqual(launch("--png", "-", data=restored.stdout).stdout, document)
        self.assertEqual(launch(*args, data=document).stdout, document)
        self.assertEqual(launch(*args, "--html", data=document).stdout,
                         launch("--demo", "--html").stdout)
        small = launch("--png", "-", data=fixture()).stdout
        self.assertEqual(launch(*args, "--gba-obj", data=small).stdout, small)
        for options, payload, reason in [
            ((*args, "--emit-png"), document.replace(b"0000", b"0080", 1), b"bit 15"),
            ((*args, "--html"), document.ljust(32769), b"32768"),
            ((*args, "--gba-obj"), document, b"24x24"),
            ((*args, "--target", "gbc"), document, b"requires --target gba"),
            (args, launch("--demo", "--target", "gbc").stdout, b"target gba"),
            (("--demo", "--emit-png"), b"", b"requires --json"),
        ]:
            result = launch(*options, data=payload)
            self.assertEqual(result.returncode, 2)
            self.assertIn(reason, result.stderr)
            self.assertEqual(result.stdout, b"")

    def test_all_gba_rgb555_words(self):
        # Four rows of mirrored stripes, repeated to fill an 8x8 tile.
        pixels = (bytes(range(16)) + bytes(reversed(range(16)))) * 2
        tile = bytes.fromhex("10325476 98badcfe efcdab89 67452301") * 2
        levels = [8 * n + n // 4 for n in range(32)]
        recovered = set()
        for start in range(0, 32768, 16):
            # An odd stride permutes the 15-bit words and varies all three
            # channels within each palette, even across adjacent entries.
            words = [(i * 0x0C41) % 32768 for i in range(start, start + 16)]
            palette = b"".join(word.to_bytes(2, "little") for word in words)
            rgb = bytes(levels[word // scale % 32]
                        for word in words for scale in (1, 32, 1024))
            with self.subTest(first_word=hex(words[0])):
                packed = bridge.convert(fixture(pixels, rgb), "gba")
                self.assertEqual(packed.palette, palette)
                self.assertEqual(packed.data, tile)
                self.assertEqual(bridge.decode(packed), bridge.Image(8, 8, rgb, pixels))
                files = Assets(export.preview(packed)).files
                self.assertEqual(files["tiles.4bpp"], tile)
                self.assertEqual(files["gba.pal"], palette)
                self.assert_preview_png(files["image"], pixels, rgb)
                recovered.update(struct.unpack("<16H", files["gba.pal"]))
        self.assertEqual(len(recovered), 32768)

    def test_all_gb_rows(self):
        # Every possible eight-pixel row, grouped into 32 maximum-sized sheets.
        # Start with independent low/high bytes and scatter into scanlines.
        for start in range(0, 65536, 2048):
            expected = bytearray()
            pixels = bytearray(128 * 128)
            for offset in range(2048):
                high, low = divmod(start + offset, 256)
                expected.extend((low, high))
                tile, y = divmod(offset, 8)
                first = (tile // 16 * 8 + y) * 128 + tile % 16 * 8
                for x in range(8):
                    pixels[first + x] = (low >> (7 - x) & 1) + 2 * (high >> (7 - x) & 1)
            packed = bridge.convert(fixture(pixels, RGB, 128, 128), "gbc")
            self.assertEqual(packed.data, expected)
            self.assertEqual(bridge.decode(packed).indices, pixels)

    def test_palette_and_size_boundaries(self):
        solid = bridge.convert(fixture(bytes(64), RGB[:3]))
        self.assertEqual(solid.palette, WORDS[:2])
        self.assertEqual(solid.data, bytes(32))
        maximum = bridge.convert(fixture(bytes(128**2), RGB * 4, 128, 128, level=0))
        self.assertEqual(len(maximum.data), 8192)
        self.assertEqual(maximum.palette, WORDS * 4)
        # All 256 possible channel values, including in unused entries.
        exact = {(n * 8 + n // 4): n for n in range(32)}
        for c in range(256):
            png = fixture(rgb=RGB + bytes((c, c, c)))
            if c in exact:
                expected = (1057 * exact[c]).to_bytes(2, "little")
                self.assertEqual(bridge.convert(png).palette, WORDS + expected)
            else:
                with self.assertRaisesRegex(ValueError, "entry 4"):
                    bridge.convert(png)

    def test_refusals(self):
        valid = fixture()
        raw = (b"\0" + STRIPES[:8]) * 8
        stream = zlib.compress(raw)
        cases = [
            (fixture(rgb=RGB * 4 + RGB[:3]), "1..16"),
            (fixture(width=9), "dimensions"), (fixture(height=136), "dimensions"),
            (fixture(height=0), "dimensions"), (fixture(mode=6), "indexed"),
            (fixture(alpha=b"\0\x80"), "transparent"), (fixture(alpha=None), "tRNS"),
            (fixture(alpha=b"\xff\0"), "transparent"), (fixture(filter_byte=1), "filter"),
            (fixture(rgb=RGB[:-1]), "RGB entries"), (fixture(rgb=RGB[:9]), "index"),
            (fixture(rgb=b"\x01" + RGB[1:]), "RGB555"),
            (valid[:-1], "truncated"), (valid + b"!", "IEND"),
            (valid[:-1] + b"\0", "CRC"), (valid[1:], "signature"),
            (fixture(stream=b"bad"), "zlib"), (fixture(stream=stream[:-1]), "declared"),
            (fixture(stream=stream * 2), "declared"), (fixture(pixels=bytes(56)), "declared"),
            (fixture(stream=zlib.compress(bytes(100000))), "declared"),
            (valid[:-12] + chunk(b"IDAT", stream) + valid[-12:], "IEND"),
        ]
        for png, reason in cases:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                bridge.convert(png)
        with self.assertRaisesRegex(ValueError, "1..4"):
            bridge.convert(fixture(rgb=RGB + RGB[:3]), "gbc")

    def assert_preview_png(self, image, pixels, rgb, width=8, height=8):
        # Check every chunk, including tRNS and CRCs, independently of DEFLATE layout.
        offset = 8
        for _ in range(3):  # Skip IHDR, PLTE and tRNS by length.
            offset += 12 + int.from_bytes(image[offset:offset + 4], "big")
        size = int.from_bytes(image[offset:offset + 4], "big")
        stream = image[offset + 8:offset + 8 + size]
        self.assertEqual(image, fixture(pixels, rgb, width, height, stream=stream))
        rows = b"".join(b"\0" + pixels[i:i + width] for i in range(0, width * height, width))
        decoder = zlib.decompressobj()
        self.assertEqual(decoder.decompress(stream), rows)
        self.assertTrue(decoder.eof)
        self.assertEqual(decoder.unused_data, b"")

    def test_cli_and_offline_assets(self):
        for target, bits, row in (("gba", 4, "10321032"), ("gbc", 2, "5533")):
            args = ("--png", "-", "--target", target)
            tiles = bytes.fromhex(row) * 8
            result = launch(*args, data=fixture())
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout), {
                "target": target, "bpp": bits, "width": 8, "height": 8,
                "transparent_index": 0, "palette_rgb555le": WORDS.hex(), "tiles": tiles.hex(),
            })
            page = launch(*args, "--html", data=fixture())
            self.assertEqual(page.returncode, 0, page.stderr)
            self.assertEqual(page.stdout, launch(*args, "--html", data=fixture(level=0)).stdout)
            files = Assets(page.stdout.decode()).files
            self.assertEqual(files[f"tiles.{bits}bpp"], tiles)
            self.assertEqual(files[f"{target}.pal"], WORDS)
            self.assert_preview_png(files["image"], STRIPES, RGB)

    def test_gba_obj_cli(self):
        pixels, data = gba_pattern(64, 64)
        png = fixture(pixels, RGB * 4, 64, 64)
        args = ("--png", "-")
        result = launch(*args, "--gba-obj", data=png)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, launch(*args, data=png).stdout)
        self.assertEqual(len(data), 2048)
        self.assertEqual(json.loads(result.stdout)["tiles"], data.hex())
        page = launch(*args, "--gba-obj", "--html", data=png)
        self.assertEqual(page.returncode, 0, page.stderr)
        self.assertIn(b"1D tile mapping", page.stdout)
        self.assertIn(b"Tile sheet only", launch("--demo", "--html").stdout)
        for options, reason in [
            (("--demo",), b"24x24"),
            (("--png", "-", "--target", "gbc", "--html"), b"requires --target gba"),
        ]:
            result = launch(*options, "--gba-obj", data=fixture())
            self.assertEqual(result.returncode, 2)
            self.assertIn(reason, result.stderr)
            self.assertEqual(result.stdout, b"")

    def test_demo(self):
        for target, size in (("gba", 288), ("gbc", 144)):
            result = launch("--demo", "--html", "--target", target)
            self.assertEqual(result.returncode, 0, result.stderr)
            files = Assets(result.stdout.decode()).files
            self.assertEqual(files["image"], export.demo())
            self.assertEqual(len(files[f"tiles.{bridge.BITS[target]}bpp"]), size)

    def test_cli_refusals_are_silent_on_stdout(self):
        for data, reason in ((bytes(32769), b"32768"), (fixture(alpha=b"\x80"), b"tRNS")):
            result = launch("--png", "-", "--html", data=data)
            self.assertEqual(result.returncode, 2)
            self.assertIn(reason, result.stderr)
            self.assertEqual(result.stdout, b"")


class ThresholdChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks = rv.lean_blocks()

    def test_fault_position_sweep(self):
        cmd = [sys.executable, "-B", boot.__file__, "--sweep"]
        result = subprocess.run(cmd, input=predicate.INTENT, capture_output=True,
                                timeout=205, check=True)
        report = json.loads(result.stdout)
        self.assertEqual(report["blocks"], [code.hex() for code in self.blocks])
        self.assertEqual(report["image_sha256"], boot.IMAGE_SHA256)
        layout = report["layout"]
        self.assertEqual((layout["flash_bytes"], layout["sram_reserved"],
                          layout["with_monitor"], report["limits"]["sram_bytes"]),
                         (144, 304, 336, 320))
        self.assertFalse(layout["monitor_fits"])
        self.assertIsNone(report["proved_ram_bound"])
        runs = report["runs"]
        self.assertEqual(len(runs), 17)
        self.assertEqual([runs[key]["total"] for key in ("fixed", "reference", "adaptive")],
                         [123, 131, 159])
        prefix = [1, 2, 3, 3, 3, 3, 3, 3]
        for i in range(1, 8):
            for name, faults in (("veto", 1), ("refuse", 3)):
                case = name if i == 7 else f"{name}_{i}"
                with self.subTest(case=case):
                    run = runs[case]
                    refused = name == "refuse"
                    commits = prefix[:i] if refused else prefix
                    self.assertEqual((run["fault_index"], run["fault_mask"], run["remaining_mask"]),
                                     (i, faults << i, 0))
                    self.assertEqual(run["committed_counts"], commits)
                    self.assertEqual(run["final_count"], commits[-1])
                    self.assertIs(run["refused"], refused)
                    self.assertEqual(run["published"], [] if refused else [3])
                    self.assertEqual(run["selected"], self.blocks[0].hex())
                    self.assertEqual(run["max_sp_depth"], 16)
                    self.assertIsNone(run["peak_ram"])
                    # Only the original trial can hit. All calls from retry on use the pair.
                    hits = max(0, i - 5)
                    self.assertEqual(run["hits"], hits)
                    indices = list(range(i + 1)) + ([i] if refused else list(range(i, 8)))
                    expected = []
                    for attempt, index in enumerate(indices):
                        trial = 1 <= attempt <= i
                        bit = int(index < 3)
                        flip = attempt == i or (refused and attempt == i + 1)
                        expected.append([index, 1 if trial else 2, bit, 100 if trial else 7,
                                         bit ^ int(flip)])
                    self.assertEqual(run["attempts"], expected)
                    self.assertEqual(run["discarded"], [[i, int(i >= 3)]] * (2 if refused else 1))
                    n = len(indices)
                    costs = dict(startup=5, dispatch=5 * n + i, reuse=4 * (i + 1) - 2 * hits,
                                 body=2 * n - i, check_and_fault=5 * n, recovery=4 if refused else 3,
                                 accumulate=3 * len(commits), publish=0 if refused else 2, shutdown=4)
                    self.assertEqual(run["costs"], costs)
                    self.assertEqual(run["total"], sum(costs.values()))
                    self.assertEqual(run["minus_fixed"], None if refused else run["total"] - 123)

    def test_fault_trace_controls(self):
        case = "refuse_2"  # The failed retry at x = 6 must leave exactly two alerts.
        result = boot.boot(boot.link(self.blocks), case)
        rows, _ = boot.trace(result.stderr)
        run = boot.compare(case, result.stderr, result.stdout, self.blocks)
        self.assertEqual(run["final_count"], 2)
        with self.assertRaisesRegex(ValueError, "publication"):
            boot.compare(case, result.stderr, bytes([2]), self.blocks)
        for pc, field in ((20, "t4"), (21, "a0"), (22, "s2"), (5, "s0"), (6, "t0"),
                          (16, "a0"), (25, "s1"), (27, "s3"), (31, "s3"), (35, "s2")):
            changed = [row.copy() for row in rows]
            next(row for row in reversed(changed) if row["pc"] == pc)[field] ^= 1
            with self.subTest(pc=pc, field=field), patch.object(boot, "trace", return_value=(changed, 0)):
                with self.assertRaisesRegex(ValueError, f"unexpected {field} at word {pc}"):
                    boot.compare(case, result.stderr, result.stdout, self.blocks)
        # Duplicate an actual addition or insert a UART store before shutdown.
        add = next(j for j, row in enumerate(rows) if row["pc"] == 26)
        stop = next(j for j, row in enumerate(rows) if row["pc"] == 31)
        for pos, extra in ((add, rows[add:add + 3]), (stop, [dict(rows[stop], pc=30)])):
            changed = rows[:pos] + extra + rows[pos:]
            with patch.object(boot, "trace", return_value=(changed, 0)):
                with self.assertRaisesRegex(ValueError, "instruction path"):
                    boot.compare(case, result.stderr, result.stdout, self.blocks)

    def test_sweep_preflight(self):
        checked = predicate.check(predicate.INTENT)
        with patch.object(boot.subprocess, "run") as launch:
            with self.assertRaisesRegex(ValueError, "budget"):
                boot.measure(checked, sweep=True, monitor=True)
            for case in ("veto_0", "refuse_8"):
                with self.assertRaisesRegex(ValueError, "unknown boot case"):
                    boot.boot(boot.link(self.blocks), case)
            launch.assert_not_called()

    def test_lean_bytes_and_registers(self):
        pair, single = self.blocks
        self.assertEqual(pair.hex(), "930570003325b500")
        self.assertEqual(single.hex(), "13257500")
        for x, y in ((-2147483648, 1), (-1, 1), (6, 1), (7, 0), (8, 0), (2147483647, 0)):
            for t in (0, 7, 100, (1 << 64) - 1):
                self.assertEqual(rv.completion(pair, x, t), [pair.hex(), 2, y, 7])
                self.assertEqual(rv.completion(single, x, t), [single.hex(), 1, y, t])
        for code in self.blocks:
            for bit in range(8 * len(code)):
                bad = bytearray(code)
                bad[bit // 8] ^= 1 << (bit % 8)
                with self.assertRaises(ValueError):
                    rv.decode(bad)
            for bad in (code[:-1], code + b"\0", code[::-1]):
                with self.assertRaises(ValueError):
                    rv.decode(bad)
        for stale in ("930580003325b500", "13258500"):
            with self.assertRaisesRegex(ValueError, "stale threshold"):
                rv.decode(bytes.fromhex(stale))

    def test_refusal_and_fallback(self):
        # x=7 distinguishes the stale cutoff 8. A live a1 must become 7.
        pair, single = (b.hex() for b in self.blocks)
        for live, fuel, reserve, offer in (
            (True, 2, 3, single), (False, 1, 3, single), (False, 2, 1, single),
            (False, 2, 2, single), (False, 2, 3, "13258500"),
            (False, 2, 3, "unknown"), (False, 2, 3, single[:-2]),
        ):
            with self.subTest(policy=(live, fuel, reserve, offer)):
                admitted = fuel == 2 and reserve >= 2
                row = {"id": 0, "in": [7, 100, live, fuel, reserve], "offer": None,
                       "hit": False, "veto": False, "done": [[pair, 2, 0, 7]] if admitted else [],
                       "commit": [[pair, 0, 7]] if admitted else []}
                trial = dict(row, offer=offer)
                doc = dict(format=rv.FORMAT, source=pair, base=dict(calls=[row], cost=None),
                           trial=dict(calls=[trial], cost=None))
                self.assertEqual(rv.compare(doc, self.blocks)["commits"], int(admitted))
                trial.update(done=[[single, 1, 0, 100]], commit=[[single, 0, 100]])
                with self.assertRaisesRegex(ValueError, "completed blocks"):
                    rv.compare(doc, self.blocks)

    def test_trace_divergence(self):
        pair, single = (b.hex() for b in self.blocks)
        for index, key, bad in (
            (0, "id", False), (0, "in", [-1, 100, False, 2, 3]),
            (1, "in", [4294967295, 100, False, 2, 3]), (1, "hit", True),
            (1, "done", []), (1, "done", [[single, 1, 1, 7]]),
            (1, "done", [[single, 2, 1, 100]]), (1, "done", [[single, 1, True, 100]]),
            (3, "done", [["13258500", 1, 0, 100]]), (6, "offer", "13258500"),
            (7, "done", [[single, 1, 0, 100]]), (7, "commit", []),
            (7, "commit", [[single, 0, 100]]), (7, "commit", [[pair, 0, 7]] * 2),
            (7, "done", [[single, 1, 0, 100], [pair, 2, 1, 7]]),
        ):
            doc = rv.sample(self.blocks)
            doc["trial"]["calls"][index][key] = bad
            with self.subTest(key=key, bad=bad), self.assertRaisesRegex(ValueError, f"call {index} "):
                rv.compare(doc, self.blocks)
        doc = rv.sample(self.blocks)
        doc["source"] = "930580003325b500"
        with self.assertRaisesRegex(ValueError, "source"):
            rv.compare(doc, self.blocks)

    def test_full_path_accounting(self):
        # Synthetic counters only. Vary overhead across the six-instruction margin.
        doc = rv.sample(self.blocks)
        cost = dict(image=64, peak_ram=96, pair=56, single=None, total=116,
                    dispatch=8, check=2, recovery=0, reuse=0, other=90)
        doc["base"]["cost"] = cost
        with self.assertRaisesRegex(ValueError, "both cost"):
            rv.compare(doc, self.blocks)
        for extra in (5, 6, 7):
            trial = dict(cost, image=68, peak_ram=112, single=64, total=110 + extra,
                         recovery=2, reuse=2, check=extra - 2)
            doc["trial"]["cost"] = trial
            self.assertEqual(rv.compare(doc, self.blocks)["reported_savings"],
                             dict(total=6 - extra, image=-4, peak_ram=-16))
        for key, bad in (("total", 116), ("pair", 54), ("single", 60), ("single", 68),
                         ("peak_ram", 67), ("check", -1), ("reuse", 2.0)):
            doc["trial"]["cost"] = dict(trial, **{key: bad})
            with self.subTest(key=key), self.assertRaises(ValueError):
                rv.compare(doc, self.blocks)

    def test_trace_limits_and_reuse_after_veto(self):
        doc = rv.sample(self.blocks)
        for path in (doc["base"], doc["trial"]):
            rows = path["calls"]
            # Repeat the prior input immediately after the veto, then reuse it.
            path["calls"] = rows + [dict(rows[5], id=i, hit=path is doc["trial"] and i > 8)
                                    for i in range(8, 512)]
        raw = json.dumps(doc, separators=(",", ":")).encode()
        bounded = rv.parse(raw.ljust(256 * 1024))
        self.assertEqual(rv.compare(bounded, self.blocks)["hits"], 505)
        bounded["trial"]["calls"][8]["hit"] = True
        with self.assertRaisesRegex(ValueError, "call 8 reuse"):
            rv.compare(bounded, self.blocks)
        for path in (doc["base"], doc["trial"]):
            path["calls"].append(dict(path["calls"][-1], id=512))
        with self.assertRaisesRegex(ValueError, "call count"):
            rv.compare(doc, self.blocks)

    def test_comparison_cli(self):
        cmd = [sys.executable, "-B", rv.__file__]
        sample = subprocess.run([*cmd, "--sample"], capture_output=True, timeout=35, check=True)
        result = subprocess.run(cmd, input=sample.stdout, capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), {
            "calls": 8, "commits": 8, "hits": 2, "rollbacks": 1,
            "body_instructions": [16, 10], "overhead_at_break_even": 6,
            "reported_savings": None,
        })
        for raw in (b'{"base":0,"base":1}', b" " * (rv.MAX_BYTES + 1),
                    sample.stdout.replace(b'"hit":true', b'"hit":false', 1)):
            result = subprocess.run(cmd, input=raw, capture_output=True, timeout=35)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(result.stdout, b"")


class PredicateChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checked = predicate.check(b"v1 i32->bool x<7")

    def test_cold_boot_paths(self):
        cmd = [sys.executable, "-B", boot.__file__]
        result = subprocess.run(cmd, input=predicate.INTENT, capture_output=True,
                                timeout=85, check=True)
        report = json.loads(result.stdout)
        self.assertEqual(report["blocks"], [code.hex() for code in self.checked.blocks])
        layout = report["layout"]
        self.assertEqual((layout["flash_bytes"], layout["padding"], layout["pair_offset"],
                          layout["single_offset"]), (144, 0, 64, 56))
        self.assertEqual((layout["static_sram"], layout["stack_reserved"],
                          layout["sram_reserved"], layout["with_monitor"]), (48, 256, 304, 336))
        self.assertFalse(layout["monitor_fits"])
        self.assertIsNone(report["proved_ram_bound"])
        runs = report["runs"]
        for name, steps, total, hits in (("fixed", 8, 123, 0), ("reference", 16, 131, 0),
                                         ("adaptive", 9, 159, 2), ("veto", 11, 174, 2),
                                         ("refuse", 11, 170, 2)):
            run = runs[name]
            refused = name == "refuse"
            self.assertEqual((run["body"], run["total"], run["hits"]), (steps, total, hits))
            self.assertEqual(sum(run["costs"].values()), total)
            self.assertEqual(run["costs"]["body"], steps)
            self.assertEqual(run["costs"]["publish"], 0 if refused else 2)
            self.assertEqual(run["costs"]["check_and_fault"], 5 * len(run["attempts"]))
            self.assertIs(run["refused"], refused)
            self.assertEqual(run["published"], [] if refused else [3])
            self.assertEqual(run["minus_fixed"], None if refused else total - 123)
            self.assertEqual(run["max_sp_depth"], 16)
            self.assertIsNone(run["peak_ram"])
            self.assertEqual(run["selected"], report["blocks"][int(name in ("fixed", "adaptive"))])
        self.assertEqual(runs["adaptive"]["costs"]["reuse"], 28)
        self.assertEqual(runs["veto"]["costs"]["recovery"], 3)
        for name, private in (("veto", 0), ("refuse", 1)):
            self.assertEqual(len(runs[name]["attempts"]), 9)
            self.assertEqual(runs[name]["attempts"][-2:], [[7, 1, 0, 100, 1], [7, 2, 0, 7, private]])
            self.assertEqual(runs[name]["discarded"], [[7, 1]] * (private + 1))
        for raw in (predicate.INTENT + b"\n", b"v1 i32->bool x<8", b"x" * 27):
            failed = subprocess.run(cmd, input=raw, capture_output=True, timeout=35)
            self.assertEqual((failed.returncode, failed.stdout), (2, b""))

    def test_boot_preflight_before_execution(self):
        image = boot.link(self.checked.blocks)
        with patch.object(boot.subprocess, "run") as launch:
            for args in (dict(live=True), dict(fuel=1), dict(reserve=2), dict(monitor=True)):
                with self.subTest(args=args), self.assertRaises(ValueError):
                    boot.measure(self.checked, **args)
            for pos in (0, 56, 64, 143):
                stale = bytearray(image)
                stale[pos] ^= 1
                with self.subTest(pos=pos), self.assertRaises(ValueError):
                    boot.boot(bytes(stale), "fixed")
            with self.assertRaisesRegex(ValueError, "budget"):
                boot.boot(image + bytes(4), "fixed")
            with self.assertRaisesRegex(ValueError, "case"):
                boot.boot(image, "other")
            launch.assert_not_called()

    def test_boot_observation_controls(self):
        blocks = self.checked.blocks
        run = boot.boot(boot.link(blocks), "veto")
        for wrong in (b"", b"\x03\x03", b"\x04"):
            with self.assertRaisesRegex(ValueError, "publication"):
                boot.compare("veto", run.stderr, wrong, blocks)
        rows, _ = boot.trace(run.stderr)
        for pc, field in ((14, "a0"), (15, "a1"), (18, "a0"), (22, "sp"), (23, "s3")):
            changed = [row.copy() for row in rows]
            next(row for row in changed if row["pc"] == pc)[field] ^= 1
            with patch.object(boot, "trace", return_value=(changed, 0)), self.assertRaises(ValueError):
                boot.compare("veto", run.stderr, run.stdout, blocks)
        with self.assertRaisesRegex(ValueError, "instruction path"):
            boot.compare("veto", run.stderr.rsplit(b" pc ", 1)[0], run.stdout, blocks)

    def test_inferred_blocks_and_load_admission(self):
        report = predicate.replay(self.checked)
        self.assertEqual(report["blocks"], ["930570003325b500", "13257500"])
        self.assertEqual(report["stream"][:6], (-2147483648, -1, 6, 7, 8, 2147483647))
        for code, scratch in zip(self.checked.blocks, (7, 100)):
            rows = [rv.completion(code, x, 100)[2:] for x in report["stream"][:6]]
            self.assertEqual(rows, [[bit, scratch] for bit in (1, 1, 1, 0, 0, 0)])
        self.assertEqual(report["layout"]["flash_reserved"], 144)
        self.assertEqual(report["limits"]["sram_bytes"], 320)
        off, on = report["loads"]["off"], report["loads"]["on"]
        self.assertEqual((off["reserved"], off["remaining"], off["fits"]), (304, 16, True))
        self.assertEqual((on["reserved"], on["remaining"], on["fits"]), (336, -16, False))
        self.assertEqual(on["runs"], {})
        for n in (off["peak_ram"], on["peak_ram"], report["proved_ram_bound"],
                  report["measured_total"]):
            self.assertIsNone(n)

    def test_bounded_canonical_source(self):
        for raw in (b"", b"v0 i32->bool x<7", b"v1 u32->bool x<7", b"v1 i32->int x<7",
                    b"v1 i32->bool y<7", b"v1 i32->bool x<=7", b"v1 i32->bool x<-0",
                    b"v1 i32->bool x<07", b"v1 i32->bool x<+7", b"13257500",
                    predicate.INTENT + b"\n", predicate.INTENT + b"\0", b"\xff",
                    predicate.INTENT + b" live=0", b"(" * 27):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                predicate.check(raw)

    def test_binding_and_call_controls(self):
        for change in (dict(source=b"v1 i32->bool x<8"), dict(policy="stale"),
                       dict(blocks=(self.checked.blocks[0], bytes.fromhex("13258500")))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                predicate.replay(self.checked._replace(**change))
        for pos in (176, 184, 200, 319):  # pair, single, padding and copied data
            image = bytearray(self.checked.image)
            image[pos] ^= 1
            with self.subTest(pos=pos), self.assertRaisesRegex(ValueError, "changed image"):
                predicate.replay(self.checked._replace(image=bytes(image)))
        for change in (dict(live=True), dict(live=0), dict(fuel=1), dict(reserve=2)):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "fresh call"):
                predicate.replay(self.checked, **change)
        with self.assertRaisesRegex(ValueError, "unknown policy"):
            predicate.simulate("unknown", self.checked.blocks, [])

    def test_recovery_against_static_compact(self):
        runs = predicate.replay(self.checked)["loads"]["off"]["runs"]
        for name, body, total in (("reference", 16, 68), ("fixed", 8, 60),
                                  ("adaptive", 9, 66), ("veto", 11, 72)):
            run = runs[name]
            self.assertEqual(run["published"], [3])
            self.assertEqual((run["body"], run["assigned"]["total"]), (body, total))
            self.assertEqual(run["minus_fixed"], total - 60)
        trial, veto = runs["adaptive"], runs["veto"]
        self.assertEqual(trial["selected"], "13257500")
        self.assertEqual((trial["hits"], veto["hits"]), (2, 2))
        self.assertEqual(veto["discarded"], [[7, 1]])
        self.assertEqual(veto["previous"], "930570003325b500")
        self.assertEqual(veto["selected"], veto["previous"])
        self.assertEqual(veto["assigned"]["recovery"], 4)

    def test_failed_retry_stops_before_publication(self):
        blocks = self.checked.blocks
        calls = mcu.sample(blocks)["loads"]["off"]["runs"]["veto"]["calls"]
        complete = rv.completion

        def failed_retry(code, x, scratch):
            row = complete(code, x, scratch)
            if code == blocks[0] and x == 2147483647:
                row[2] = 1
            return row

        with patch.object(rv, "completion", failed_retry), self.assertRaisesRegex(
                ValueError, "failed reference retry"):
            predicate.simulate("veto", blocks, calls)

    def test_predicate_cli(self):
        cmd = [sys.executable, "-B", predicate.__file__]
        ok = subprocess.run(cmd, input=predicate.INTENT, capture_output=True, timeout=35, check=True)
        report = json.loads(ok.stdout)
        self.assertEqual(report["loads"]["off"]["runs"]["veto"]["published"], [3])
        for raw, reason in ((b"v1 i32->bool x<8", b"predicate intent"),
                            (b"v1 i32->bool x<-2147483648", b"predicate intent"),
                            (b"v1 i32->bool x<2147483648", b"predicate literal"),
                            (b"v2 i32->bool x<7", b"predicate format"),
                            (b"x" * 27, b"predicate size")):
            result = subprocess.run(cmd, input=raw, capture_output=True, timeout=35)
            self.assertEqual((result.returncode, result.stdout), (2, b""))
            self.assertIn(reason, result.stderr)


class FootprintChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks = rv.lean_blocks()

    def test_resident_boundary(self):
        doc = dict(footprint.sample(self.blocks), budget=32, loads=None)
        report = footprint.audit(doc, self.blocks)
        self.assertIsNone(report["loads"])
        self.assertEqual(report["layout"], dict(
            elf_bytes=132, base=0x80000000, initialized=12, zero_fill=20, writable_zero=0,
            gaps=0, resident=32, remaining=0, pair_file=120, single_file=128))
        with self.assertRaisesRegex(ValueError, "resident budget"):
            footprint.audit(dict(doc, budget=31), self.blocks)
        elf = bytes.fromhex(doc["elf"])
        padded = elf.ljust(footprint.MAX_ELF, b"\0")
        layout = footprint.audit(dict(doc, elf=padded.hex()), self.blocks)["layout"]
        self.assertEqual(layout, dict(report["layout"], elf_bytes=262144))
        with self.assertRaisesRegex(ValueError, "ELF hex length"):
            footprint.audit(dict(doc, elf=padded.hex() + "00"), self.blocks)

    def test_reject_bad_placement_and_bytes(self):
        doc = footprint.sample(self.blocks)
        elf = bytes.fromhex(doc["elf"])
        for offset, fmt, value, error in (
            (4, "B", 1, "header"), (5, "B", 2, "header"), (18, "H", 62, "header"),
            (48, "I", 1, "header"), (56, "H", 33, "table"), (32, "Q", 80, "table"),
            (64, "I", 2, "unsupported"), (68, "I", 4, "executable"),
            (88, "Q", 0, "unsupported"), (96, "Q", 11, "executable"),
            (104, "Q", 11, "bounds"), (104, "Q", (1 << 64) - 1, "bounds"),
            (112, "Q", 3, "segment alignment"), (112, "Q", 16, "segment alignment"),
            (122, "B", 128, "stale threshold"), (130, "B", 133, "stale threshold"),
        ):
            changed = bytearray(elf)
            struct.pack_into("<" + fmt, changed, offset, value)
            with self.subTest(offset=offset, value=value), self.assertRaisesRegex(ValueError, error):
                footprint.audit(dict(doc, elf=changed.hex()), self.blocks)
        for change, error in (
            (dict(elf=elf[:-1].hex()), "segment bounds"),
            (dict(single=doc["single"] + 2), "instruction alignment"),
            (dict(pair=doc["pair"] + 4), "ADDI"),
            (dict(single=doc["single"] + 4), "executable"),
            (dict(pair=False), "address"),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                footprint.audit(dict(doc, **change), self.blocks)

    def test_split_layout_and_stack(self):
        # Separate executable loads and a writable stack. File data is in reverse PC order.
        start = 0x1000
        header = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 243, 1,
                             start, 64, 0, 0, 64, 56, 3, 0, 0, 0)

        def segment(pc, offset, length, size, flags):
            return struct.pack("<IIQQQQQQ", 1, flags, offset, pc, pc, length, size, 4)

        first = segment(start, 236, 8, 8, 5)
        second = segment(start + 16, 232, 4, 4, 5)
        stack = segment(start + 32, 244, 0, 16, 6)
        code = self.blocks[1] + self.blocks[0]
        doc = dict(footprint.sample(self.blocks), pair=start, single=start + 16, budget=56,
                   elf=(header + first + second + stack + code).hex())
        for load in doc["loads"].values():
            load.update(stack_in_elf=16, stack_extra=0)
        report = footprint.audit(doc, self.blocks)
        self.assertEqual(report["layout"], dict(
            elf_bytes=244, base=start, initialized=12, zero_fill=16, writable_zero=16,
            gaps=20, resident=48, remaining=8, pair_file=236, single_file=232))
        self.assertEqual(report["loads"]["on"]["remaining"], 0)
        with self.assertRaisesRegex(ValueError, "on reservation"):
            footprint.audit(dict(doc, budget=55), self.blocks)
        for bad, error in ((first, "overlap"), (segment(start + 16, 232, 4, 4, 4), "executable")):
            with self.assertRaisesRegex(ValueError, error):
                footprint.audit(dict(doc, elf=(header + first + bad + stack + code).hex()), self.blocks)

    def test_linker_padding(self):
        # Replay the program header sizes from LLD with the property note
        # after or before a 64-byte BSS. No linker or saved ELF required.
        doc = dict(footprint.sample(self.blocks), loads=None, budget=112)
        base = doc["pair"]
        header = bytearray.fromhex(doc["elf"][:128])
        struct.pack_into("<H", header, 56, 2)
        for file_size, initialized, zero in ((5160, 108, 0), (5096, 44, 64)):
            elf = header.ljust(file_size, b"\0")
            struct.pack_into("<II6Q", elf, 64, 1, 5, 4096, base, base, 12, 12, 4096)
            struct.pack_into("<II6Q", elf, 120, 1, 6, 4112, base + 16, base + 16,
                             96 - zero, 96, 4096)
            elf[4096:4108] = b"".join(self.blocks)
            layout = footprint.audit(dict(doc, elf=elf.hex()), self.blocks)["layout"]
            self.assertEqual((layout["initialized"], layout["zero_fill"]), (initialized, zero))
            self.assertEqual((layout["resident"], layout["gaps"]), (112, 4))

    def test_monitor_and_unknowns(self):
        doc = footprint.sample(self.blocks)
        runs = doc["loads"]["on"]["runs"]
        runs["adaptive"].update(stack_used=16, peak_ram=61)
        loads = footprint.audit(doc, self.blocks)["loads"]
        self.assertEqual([loads[m]["remaining"] for m in ("off", "on")], [16, 8])
        for policy, body, total in (("reference", 16, 56), ("fixed", 8, 48),
                                    ("adaptive", 9, 54), ("veto", 11, 60)):
            off, on = (loads[m]["runs"][policy] for m in ("off", "on"))
            self.assertEqual((off["alerts"], off["body"], off["total"]), (3, body, total))
            self.assertEqual((on["minus_off"], on["minus_fixed"]), (8, total - 48))
            self.assertIsNone(off["peak_ram"])
            self.assertIsNone(off["stack_used"])
        self.assertEqual(loads["on"]["runs"]["adaptive"]["remaining_at_peak"], 3)
        runs["fixed"]["instructions"] = None
        report = footprint.audit(doc, self.blocks)["loads"]["on"]["runs"]
        self.assertIsNone(report["fixed"]["minus_off"])
        self.assertIsNone(report["adaptive"]["minus_fixed"])

    def test_reject_bad_load_evidence(self):
        for key, bad, error in (
            ("stack_used", 17, "stack high"), ("peak_ram", 55, "peak RAM"),
            ("peak_ram", 65, "peak RAM"), ("peak_ram", True, "peak RAM"),
        ):
            doc = footprint.sample(self.blocks)
            doc["loads"]["on"]["runs"]["adaptive"][key] = bad
            with self.subTest(key=key, bad=bad), self.assertRaisesRegex(ValueError, error):
                footprint.audit(doc, self.blocks)
        for reason in ("embedded stack", "different stream", "committed effects", "instruction total",
                       "monitor charge", "fixed compact", "veto count", "changed with monitor"):
            doc = footprint.sample(self.blocks)
            load = doc["loads"]["on"]
            runs = load["runs"]
            if reason == "embedded stack":
                load["stack_in_elf"] = 1
            elif reason == "different stream":
                runs["adaptive"]["calls"][0]["in"][0] = 0
            elif reason == "committed effects":
                runs["veto"]["calls"][-1]["commit"] *= 2
            elif reason == "instruction total":
                runs["veto"]["instructions"]["total"] -= 2
            elif reason == "monitor charge":
                runs["reference"]["instructions"].update(monitor=0, other=40)
            elif reason == "fixed compact":
                runs["fixed"]["calls"][0] = runs["reference"]["calls"][0]
            elif reason == "veto count":
                runs["veto"] = runs["adaptive"]
            else:
                runs["adaptive"]["calls"][0]["offer"] = "unknown"
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                footprint.audit(doc, self.blocks)

    def test_footprint_cli(self):
        cmd = [sys.executable, "-B", footprint.__file__]
        sample = subprocess.run([*cmd, "--sample"], capture_output=True, timeout=35, check=True)
        raw = sample.stdout.ljust(footprint.MAX_INPUT)
        result = subprocess.run(cmd, input=raw, capture_output=True, timeout=35, check=True)
        self.assertEqual(json.loads(result.stdout)["layout"]["resident"], 32)
        for bad in (raw + b" ", b'{"elf":0,"elf":1}', sample.stdout.replace(b"13257500", b"13258500", 1)):
            result = subprocess.run(cmd, input=bad, capture_output=True, timeout=35)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(result.stdout, b"")


class StackEvidenceChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks = rv.lean_blocks()

    def setUp(self):
        self.doc = footprint.stack_sample(self.blocks)
        self.stack = self.doc["stacks"][0]
        self.load = self.doc["loads"]["on"]
        self.run = self.load["runs"]["adaptive"]
        self.obs = self.run["snapshots"][0]

    def audit(self):
        return footprint.audit(self.doc, self.blocks)["loads"]

    def test_changing_arrivals(self):
        loads = self.audit()
        off, on = loads["off"], loads["on"]
        self.assertEqual((off["remaining"], on["remaining"]), (80, 32))
        self.assertEqual((on["stack_reserved"], on["reserved"]), (4112, 4192))
        fixed = off["runs"]["fixed"]["stacks"][0]
        self.assertEqual((fixed["usable"], fixed["guard"], fixed["observed"],
                          fixed["unchanged_prefix"]), (4096, 16, 768, 3328))
        adaptive = off["runs"]["adaptive"]["stacks"][0]
        self.assertEqual((adaptive["fill_depth"], adaptive["sp_depth"], adaptive["sp_minus_fill"],
                          adaptive["observed"], adaptive["remaining_usable"]),
                         (768, 1024, 256, 1024, 3072))
        for policy, extra, depth in (("reference", 8, -128), ("fixed", 0, 0),
                                     ("adaptive", 6, 256), ("veto", 12, 384)):
            run = on["runs"][policy]
            self.assertEqual((run["queue_peak"], run["alerts"]), (4, 3))
            self.assertEqual((run["monitor"], run["minus_off"], run["minus_fixed"]), (8, 8, extra))
            stack = run["stacks"][0]
            self.assertEqual((stack["minus_off"], stack["minus_fixed"]), (32, depth))
            self.assertIsNone(run["remaining_at_peak"])

    def test_sparse_and_untouched(self):
        top = self.stack["top"]
        self.obs.update(after=self.obs["before"], min_sp=top - 2048)
        obs = self.audit()["on"]["runs"]["adaptive"]["stacks"][0]
        self.assertEqual((obs["fill_depth"], obs["observed"]), (0, 2048))
        self.obs["min_sp"] = None
        for depth in (0, 1, 7, 9, 769, 4095, 4096):
            after = bytearray.fromhex(self.obs["before"])
            if depth:
                after[-depth] = 0
            self.obs["after"] = after.hex()
            obs = self.audit()["on"]["runs"]["adaptive"]["stacks"][0]
            self.assertEqual((obs["observed"], obs["unchanged_prefix"]), (depth, 4096 - depth))
            self.assertIsNone(obs["sp_minus_fill"])
        self.obs["min_sp"] = top
        obs = self.audit()["on"]["runs"]["adaptive"]["stacks"][0]
        self.assertEqual((obs["sp_minus_fill"], obs["remaining_usable"]), (-4096, 0))

    def test_second_stack_and_alignment_gap(self):
        # Outside PT_LOAD, at the monitor reservation's end. Include unused top padding.
        start = self.stack["top"] + 48
        self.doc["stacks"].append(dict(start=start, low=start + 4, top=start + 16, end=start + 32))
        before = "a5" * 4 + "aa" * 12
        for load in self.doc["loads"].values():
            for run in load["runs"].values():
                run["snapshots"].append(dict(start=start, before=before, after=before, min_sp=None))
        on = self.audit()["on"]
        self.assertEqual((on["stack_reserved"], on["reserved"], on["remaining"]), (4144, 4224, 0))
        second = on["runs"]["fixed"]["stacks"][1]
        self.assertEqual((second["reserved"], second["usable"], second["guard"]), (32, 12, 4))
        self.doc["budget"] -= 1
        with self.assertRaisesRegex(ValueError, "outside RAM budget"):
            self.audit()

    def test_reservation_map(self):
        base, top = self.doc["pair"], self.stack["top"]
        for other, error in (
            ([], "incomplete"),
            ([[base + 12, base + 32]], "writable zero-fill"),
            ([[base + 16, base + 33]], "overlap"),
            ([[base + 16, base + 32], [top, top + 32], [top + 31, top + 33]], "overlap"),
            ([[base + 16, base + 32], [top, top + 81]], "outside RAM"),
        ):
            self.load["other"] = other
            with self.subTest(other=other), self.assertRaisesRegex(ValueError, error):
                self.audit()
        self.doc["stacks"].append(self.stack.copy())
        with self.assertRaisesRegex(ValueError, "overlap"):
            self.audit()

    def test_reject_misplaced_stack(self):
        # Leave the aggregate writable capacity unchanged, but move the stack into RX.
        self.stack["start"] = self.doc["pair"]
        with self.assertRaisesRegex(ValueError, "writable zero-fill"):
            self.audit()
        self.stack["start"] = self.stack["low"] - 16
        self.stack["end"] += 16
        with self.assertRaisesRegex(ValueError, "writable zero-fill"):
            self.audit()
        self.stack["end"] += 16384
        with self.assertRaisesRegex(ValueError, "stack byte limit"):
            self.audit()

    def test_reject_bad_snapshots(self):
        before, after = self.obs["before"], self.obs["after"]
        for key, value, error in (
            ("before", "00" + before[2:], "guard"), ("after", "00" + after[2:], "guard"),
            ("before", before[:-2] + "00", "initial stack fill"),
            ("after", after[::2], "byte length"), ("after", after.upper(), "hex encoding"),
            ("start", self.stack["start"] + 16, "snapshot address"),
            ("min_sp", self.stack["low"] - 16, "pointer"),
            ("min_sp", self.stack["top"] + 16, "pointer"),
            ("min_sp", self.stack["top"] - 1, "pointer"), ("min_sp", False, "pointer"),
        ):
            original = self.obs[key]
            self.obs[key] = value
            with self.subTest(key=key, error=error), self.assertRaisesRegex(ValueError, error):
                self.audit()
            self.obs[key] = original
        self.doc["unit"] = "words"
        with self.assertRaisesRegex(ValueError, "stack unit"):
            self.audit()

    def test_mismatched_work_or_cost(self):
        for arrivals, error in (([1] * 8, "different arrivals"), ([0] * 8, "empty queue"),
                                ([2] * 8, "unfinished work"), ([True] * 8, "arrival size")):
            self.run["arrivals"] = arrivals
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                self.audit()
        self.run["arrivals"] = self.load["runs"]["fixed"]["arrivals"]
        self.run["instructions"] = None
        with self.assertRaisesRegex(ValueError, "missing instruction"):
            self.audit()

    def test_same_calls_at_different_queue_depths(self):
        self.doc["budget"] = 4192
        for arrivals in ([1] * 8, [8] + [0] * 7):
            for load in self.doc["loads"].values():
                for run in load["runs"].values():
                    run["arrivals"] = arrivals
            on = self.audit()["on"]
            self.assertEqual(on["remaining"], 0)
            self.assertEqual([r["queue_peak"] for r in on["runs"].values()], [arrivals[0]] * 4)
        self.run["peak_ram"] = 4191
        with self.assertRaisesRegex(ValueError, "peak RAM"):
            self.audit()
        self.run["peak_ram"] = None
        self.doc["budget"] -= 1
        with self.assertRaisesRegex(ValueError, "outside RAM budget"):
            self.audit()

    def test_stack_cli(self):
        cmd = [sys.executable, "-B", footprint.__file__]
        sample = subprocess.run([*cmd, "--stack-sample"], capture_output=True, timeout=35, check=True)
        result = subprocess.run(cmd, input=sample.stdout, capture_output=True, timeout=35, check=True)
        self.assertEqual(json.loads(result.stdout)["loads"], self.audit())
        bad = sample.stdout.replace(b"13257500", b"13258500", 1)
        result = subprocess.run(cmd, input=bad, capture_output=True, timeout=35)
        self.assertEqual((result.returncode, result.stdout), (2, b""))
        self.assertIn(b"stale threshold", result.stderr)


class MCUEvidenceChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks = rv.lean_blocks()

    def setUp(self):
        self.doc = mcu.sample(self.blocks)
        self.flash = self.doc["flash"]["base"]
        self.ram = self.doc["sram"]["base"]
        self.on = self.doc["loads"]["on"]

    def audit(self):
        return mcu.audit(self.doc, self.blocks)

    def test_separate_budgets(self):
        self.assertEqual(self.audit()["layout"], dict(
            elf_bytes=320, pair_file=176, single_file=184, flash_resident=128,
            initialized=16, zero_fill=32, flash_gaps=0, flash_reserved=144, flash_remaining=0))
        for budget in (303, 304, 320, 335, 336):
            self.doc["sram"]["budget"] = budget
            loads = self.audit()["loads"]
            for mode, monitor in (("off", 0), ("on", 32)):
                load = loads[mode]
                self.assertEqual((load["stack_reserved"], load["reuse"], load["other"],
                                  load["monitor"], load["gaps"]), (256, 16, 16, monitor, 0))
                self.assertEqual(load["reserved"], 304 + monitor)
                self.assertEqual(load["remaining"], budget - 304 - monitor)
                self.assertEqual(load["fits"], budget >= 304 + monitor)
        self.doc["flash"]["budget"] = 143
        report = self.audit()
        self.assertEqual(report["layout"]["flash_remaining"], -1)
        self.assertFalse(any(load["fits"] for load in report["loads"].values()))

    def test_placement_gaps(self):
        # Move only the initialization source and the external monitor.
        elf = bytearray.fromhex(self.doc["elf"])
        struct.pack_into("<Q", elf, 144, self.flash + 136)
        self.doc["elf"] = elf.hex()
        self.doc["copies"][0][0] += 8
        self.on["monitor"] = [self.ram + 320, self.ram + 352]
        report = self.audit()
        layout, on = report["layout"], report["loads"]["on"]
        self.assertEqual((layout["flash_gaps"], layout["flash_reserved"]), (8, 152))
        self.assertEqual((on["gaps"], on["reserved"], on["remaining"]), (16, 352, -16))
        self.doc["flash"]["budget"] = 152
        self.doc["sram"]["budget"] = 352
        self.assertTrue(self.audit()["loads"]["on"]["fits"])

    def test_lld_initialization_ranges(self):
        # Replay LLD 23.1.1 PT_LOADs without requiring a linker. A 32-byte
        # property note after BSS makes the whole writable tail file-backed.
        for length, rx, data, memory in ((9224, 128, 80, 80), (9160, 160, 16, 48),
                                          (9160, 128, 16, 48)):
            elf = bytearray.fromhex(self.doc["elf"][:128]).ljust(length, b"\0")
            struct.pack_into("<II6Q", elf, 64, 1, 5, 4096, self.flash, self.flash, rx, rx, 4096)
            struct.pack_into("<II6Q", elf, 120, 1, 6, 8192, self.ram, self.flash + rx,
                             data, memory, 4096)
            elf[4096:4108] = b"".join(self.blocks)
            self.doc["elf"] = elf.hex()
            self.doc["copies"][0][0] = self.flash + rx
            if data == 80:
                with self.assertRaisesRegex(ValueError, "copy map"):
                    self.audit()
                continue
            report = self.audit()
            self.assertEqual(report["layout"]["flash_reserved"], rx + 16)
            self.assertEqual(report["loads"]["on"]["fits"], rx == 128)

    def test_wrong_startup_or_code(self):
        for key, value, error in (
            ("copies", [], "copy map"),
            ("copies", [[self.flash + 136, self.ram, 16]], "copy map"),
            ("copies", [[self.flash + 128, self.ram + 8, 16]], "copy map"),
            ("copies", [[self.flash + 128, self.ram, 8]], "copy map"),
            ("zeros", [[self.ram + 8, self.ram + 48]], "zero map"),
            ("zeros", [], "zero map"),
            ("single", self.flash + 10, "instruction alignment"),
            ("pair", self.ram, "executable"),
        ):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, error):
                mcu.audit(dict(self.doc, **{key: value}), self.blocks)
        for offset, fmt, value, error in (
            (68, "I", 7, "writable SRAM"), (124, "I", 5, "identity"),
            (128, "Q", 296, "overlapping file"),
            (136, "Q", self.ram + 4, "segment alignment"),
            (144, "Q", self.flash + 120, "overlapping flash"),
            (144, "Q", self.flash + 132, "startup alignment"),
            (144, "Q", self.flash + 136, "copy map"),
            (144, "Q", self.flash + 248, "outside flash"),
            (152, "Q", 12, "startup alignment"), (160, "Q", 47, "startup alignment"),
            (178, "B", 128, "stale threshold"), (186, "B", 133, "stale threshold"),
            (176, "B", 0, "ADDI"),
        ):
            elf = bytearray.fromhex(self.doc["elf"])
            struct.pack_into("<" + fmt, elf, offset, value)
            with self.subTest(offset=offset, value=value), self.assertRaisesRegex(ValueError, error):
                mcu.audit(dict(self.doc, elf=elf.hex()), self.blocks)

    def test_physical_regions_and_state(self):
        for key, value, error in (
            ("sram", dict(self.doc["sram"], base=self.flash), "overlapping regions"),
            ("flash", dict(self.doc["flash"], base=2**64 - 128), "region bounds"),
            ("flash", dict(self.doc["flash"], budget=True), "budget"),
            ("sram", dict(self.doc["sram"], budget=513), "region bounds"),
            ("reuse", [self.ram, self.ram + 16], "writable zero-fill"),
            ("reuse", self.doc["other"][0], "overlapping reservations"),
            ("other", [], "incomplete"),
        ):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, error):
                mcu.audit(dict(self.doc, **{key: value}), self.blocks)
        for monitor, error in ((None, "monitor reservation"),
                               ([self.ram + 303, self.ram + 335], "overlapping reservations"),
                               ([self.ram + 504, self.ram + 536], "outside RAM")):
            self.on["monitor"] = monitor
            with self.assertRaisesRegex(ValueError, error):
                self.audit()

    def test_matched_work_and_full_costs(self):
        loads = self.audit()["loads"]
        for policy, total in (("reference", 68), ("fixed", 60), ("adaptive", 66), ("veto", 72)):
            off, on = (loads[mode]["runs"][policy] for mode in ("off", "on"))
            self.assertEqual((off["alerts"], off["queue_peak"], off["startup"]), (3, 4, 12))
            self.assertEqual((off["total"], on["minus_off"], on["minus_fixed"]), (total, 8, total - 60))
            self.assertIsNone(on["peak_ram"])
        run = self.on["runs"]["veto"]
        cost = run["instructions"]
        for change, error in ((dict(startup=0, other=44), "startup charge"),
                              (dict(total=68), "instruction total"),
                              (dict(recovery=0), "instruction total")):
            run["instructions"] = dict(cost, **change)
            with self.assertRaisesRegex(ValueError, error):
                self.audit()
        run["instructions"] = None
        run["peak_ram"] = 337
        on = self.audit()["loads"]["on"]
        self.assertFalse(on["fits"])
        veto = on["runs"]["veto"]
        self.assertEqual(veto["remaining_at_peak"], -1)
        for key in ("total", "startup", "minus_off", "minus_fixed"):
            self.assertIsNone(veto[key])
        run["arrivals"] = [1] * 8
        with self.assertRaisesRegex(ValueError, "different arrivals"):
            self.audit()
        run["arrivals"] = self.on["runs"]["fixed"]["arrivals"]
        run["calls"][-1]["commit"] *= 2
        with self.assertRaisesRegex(ValueError, "committed effects"):
            self.audit()

    def test_mcu_cli(self):
        cmd = [sys.executable, "-B", mcu.__file__]
        sample = subprocess.run([*cmd, "--sample"], capture_output=True, timeout=35, check=True)
        result = subprocess.run(cmd, input=sample.stdout, capture_output=True, timeout=35, check=True)
        self.assertEqual(json.loads(result.stdout), self.audit())
        self.doc["sram"]["budget"] = 320
        result = subprocess.run(cmd, input=json.dumps(self.doc).encode(), capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 1)
        loads = json.loads(result.stdout)["loads"]
        self.assertTrue(loads["off"]["fits"])
        self.assertFalse(loads["on"]["fits"])
        self.doc["copies"] = []
        result = subprocess.run(cmd, input=json.dumps(self.doc).encode(), capture_output=True, timeout=35)
        self.assertEqual((result.returncode, result.stdout), (2, b""))
        self.assertIn(b"copy map", result.stderr)


class RollingMCUChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks = rv.lean_blocks()

    def setUp(self):
        self.doc = rolling.sample(self.blocks)
        self.on = self.doc["loads"]["on"]["runs"]
        self.run = self.on["trial_swap"]

    def audit(self):
        return rolling.audit(self.doc, self.blocks)

    def test_swapped_equal_counts_and_admission_edges(self):
        for stride in (1, 2):
            self.doc = rolling.sample(self.blocks, [[[7] * stride, [7] * stride]])
            for budget in (367, 368, 399, 400):
                self.doc["sram"]["budget"] = budget
                report = self.audit()
                self.assertEqual(report["layout"]["flash_reserved"], 144)
                for mode, reserved in (("off", 368), ("on", 400)):
                    load = report["loads"][mode]
                    self.assertEqual((load["reserved"], load["remaining"], load["fits"]),
                                     (reserved, budget - reserved, budget >= reserved))
                    self.assertEqual((load["reuse"], load["stage"], load["windows"]), (8, 8, 64))
                    for policy, run in load["runs"].items():
                        self.assertEqual(run["counts"], dict(A=[1, 0], B=[1, 2 - stride]))
                        self.assertEqual(run["publications"], 4)
                        if policy.endswith("_swap"):
                            self.assertEqual((run["retries"], run["body"]), (2, 32 + 2 * stride))
                            rows = self.doc["loads"][mode]["runs"][policy]["rows"]
                            self.assertEqual([r["before"] for r in rows[2:]], [[8, 2, 1], [8, 1, 1]])
                            self.assertEqual([r["attempts"][0][3] for r in rows[2:]], [2 - stride, 0])
                            self.assertEqual([r["commit"] for r in rows[2:]],
                                             [[["A", 8 + stride, "full", 0, 0]],
                                              [["B", 8 + stride, "full", 2 - stride, 2 - stride]]])

    def test_same_successor_still_requires_private_retry(self):
        self.doc = rolling.sample(self.blocks, [[[7, 7], [7, 7]]])
        row = self.doc["loads"]["off"]["runs"]["rolling_swap"]["rows"][2]
        self.assertEqual([a[2:] for a in row["attempts"]], [[0, 0], [0, 0]])
        for field, value, error in (
            ("before", [8, 1, 1], "prior job state"),
            ("veto", False, "stale veto"),
            ("attempts", row["attempts"][:1], "private attempts"),
            ("attempts", row["attempts"][::-1], "required slide"),
            ("commit", [], "publication"),
            ("commit", row["commit"] * 2, "publication"),
            ("commit", [["A", 10, "slide", 0, 0]], "publication"),
        ):
            original = row[field]
            row[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                self.audit()
            row[field] = original

    def test_job_identity_order_and_retry_inputs(self):
        rows = self.run["rows"]
        self.assertEqual(rows[4]["before"], [9, 0, 0])
        self.assertEqual(rows[5]["before"], [9, 1, 1])
        for row, field, value, error in (
            (2, "job", "B", "job order"),
            (3, "before", [8, 2, 1], "prior job state"),
            (4, "before", [8, 0, 0], "prior job state"),
            (5, "before", [9, 0, 0], "prior job state"),
            (4, "veto", True, "stale veto"),
            (7, "commit", [["B", 12, "slide", 128, True]], "publication"),
        ):
            original = rows[row][field]
            rows[row][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                self.audit()
            rows[row][field] = original
        # The substituted sample has the same predicate. A count or byte
        # comparison alone would miss the wrong retry input.
        rows[2]["attempts"][1][1][-1][0] = 8
        with self.assertRaisesRegex(ValueError, "private attempts"):
            self.audit()

    def test_equal_count_cannot_hide_reordered_bits(self):
        row = self.on["rolling"]["rows"][-1]
        self.assertEqual(row["attempts"], [["slide", [[7, 0], [-1, 1]], 128, 1]])
        # Both the staged and the published byte agree with one another,
        # but put the newest alert one position too early.
        row["attempts"][0][2] = row["commit"][0][3] = 64
        with self.assertRaisesRegex(ValueError, "private attempts"):
            self.audit()
        row["attempts"][0][2] = row["commit"][0][3] = 128
        row["attempts"][0][1][1][1] = 0
        with self.assertRaisesRegex(ValueError, "private attempts"):
            self.audit()

    def test_pinned_work_and_decoded_block(self):
        for work, error in (([], "round count"), ([[[7], [7]]] * 32, "round count"),
                            ([[[7]]], "job pair"), ([[[7], []]], "stride"),
                            ([[[7], [7, 7, 7]]], "stride"), ([[[8], [7]]], "first append"),
                            ([[[True], [7]]], "signed input"), ([[[7], [2**31]]], "signed input")):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                rolling.audit(dict(self.doc, work=work), self.blocks)
        for call in ([self.doc["pair"], False, 2], [self.doc["single"], True, 2],
                     [self.doc["single"], False, 1]):
            self.run["call"] = call
            with self.assertRaisesRegex(ValueError, "fresh single"):
                self.audit()
        self.run["call"] = [self.doc["single"], False, 2]
        for offset, value, error in ((178, 128, "stale threshold"), (186, 133, "stale threshold"),
                                     (184, 0, "SLTI")):
            elf = bytearray.fromhex(self.doc["elf"])
            elf[offset] = value
            with self.assertRaisesRegex(ValueError, error):
                rolling.audit(dict(self.doc, elf=elf.hex()), self.blocks)
        self.doc["work"][1][0].reverse()
        with self.assertRaisesRegex(ValueError, "private attempts"):
            self.audit()

    def test_full_costs_and_unknowns(self):
        loads = self.audit()["loads"]
        for policy, body, total, delta in (
            ("full", 64, 124, 24), ("rolling", 24, 100, 0), ("trial", 30, 114, 14),
            ("rolling_swap", 40, 124, 0), ("trial_swap", 46, 138, 14),
        ):
            off, on = (loads[k]["runs"][policy] for k in ("off", "on"))
            self.assertEqual(off["counts"], dict(A=[1, 0, 1, 2], B=[1, 1, 0, 1]))
            self.assertEqual((off["body"], off["total"], on["minus_off"]), (body, total, 8))
            self.assertEqual((on["minus_full"], on["minus_best"]), (total - 124, delta))
            self.assertIsNone(on["peak_ram"])
        cost = self.run["instructions"]
        for key, error in (("recovery", "recovery charge"), ("monitor", "monitor charge"),
                           ("reuse", "reuse charge"), ("check", "missing charge")):
            self.run["instructions"] = dict(cost, **{key: 0}, other=cost["other"] + cost[key])
            with self.assertRaisesRegex(ValueError, error):
                self.audit()
        self.run["instructions"] = dict(cost, total=cost["total"] - 16)
        with self.assertRaisesRegex(ValueError, "instruction total"):
            self.audit()
        self.run["instructions"] = cost
        self.on["rolling_swap"]["instructions"] = None
        self.run["peak_ram"] = 401
        load = self.audit()["loads"]["on"]
        self.assertFalse(load["fits"])
        trial = load["runs"]["trial_swap"]
        self.assertEqual((trial["remaining_at_peak"], trial["minus_full"]), (-1, 14))
        self.assertIsNone(trial["minus_rolling"])
        self.assertIsNone(trial["minus_best"])

    def test_padded_state_and_stack(self):
        base = self.doc["sram"]["base"]
        for key, start, end, error in (
            ("stage", 24, 27, "stage allocation"), ("reuse", 16, 23, "reuse allocation"),
            ("windows", 304, 367, "windows allocation"), ("windows", 305, 369, "windows allocation"),
            ("windows", 300, 364, "overlapping"), ("windows", 308, 372, "overlapping"),
        ):
            bad = dict(self.doc, **{key: [base + start, base + end]})
            if key in ("stage", "reuse"):
                bad["other"] = [[base + end, base + (32 if key == "stage" else 24)], *bad["other"]]
            if start == 305:
                self.doc["loads"]["on"]["monitor"] = [base + 384, base + 416]
            with self.subTest(key=key, start=start), self.assertRaisesRegex(ValueError, error):
                rolling.audit(bad, self.blocks)
            self.doc["loads"]["on"]["monitor"] = [base + 368, base + 400]
        self.doc["windows"] = [base + 312, base + 384]
        self.doc["loads"]["on"]["monitor"] = [base + 384, base + 416]
        on = self.audit()["loads"]["on"]
        self.assertEqual((on["gaps"], on["windows"], on["remaining"]), (8, 72, -16))
        self.run["snapshots"][0]["min_sp"] += 1
        with self.assertRaisesRegex(ValueError, "stack pointer"):
            self.audit()

    def test_limits_and_monitor_path(self):
        self.doc = rolling.sample(self.blocks, [[[7, 7], [7, 7]]] * 31)
        self.assertEqual(self.audit()["loads"]["on"]["runs"]["full"]["body"], 512)
        # Two seed recounts, two failed slides and their retries, then
        # sixty full recounts would need 516 instructions.
        off = self.doc["loads"]["off"]["runs"]
        trial = off["trial_swap"]
        for row, full in zip(trial["rows"][4:], off["full"]["rows"][4:]):
            row.update(attempts=full["attempts"], commit=full["commit"])
        trial["instructions"] = None
        with self.assertRaisesRegex(ValueError, "block count"):
            self.audit()
        self.doc = rolling.sample(self.blocks)
        runs = self.doc["loads"]["on"]["runs"]
        runs["trial"] = runs["rolling"]
        with self.assertRaisesRegex(ValueError, "changed with monitor"):
            self.audit()

    def test_rolling_cli(self):
        cmd = [sys.executable, "-B", rolling.__file__]
        sample = subprocess.run([*cmd, "--sample"], capture_output=True, timeout=35, check=True)
        result = subprocess.run(cmd, input=sample.stdout, capture_output=True, timeout=35, check=True)
        self.assertEqual(json.loads(result.stdout), self.audit())
        self.doc["sram"]["budget"] = 399
        result = subprocess.run(cmd, input=json.dumps(self.doc).encode(), capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(json.loads(result.stdout), self.audit())
        self.run["rows"][2]["commit"] *= 2
        result = subprocess.run(cmd, input=json.dumps(self.doc).encode(), capture_output=True, timeout=35)
        self.assertEqual((result.returncode, result.stdout), (2, b""))
        self.assertIn(b"publication", result.stderr)


class RollingRetentionChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks = rv.lean_blocks()

    def setUp(self):
        self.doc = retention.sample(self.blocks)
        self.runs = self.doc["loads"]["off"]["runs"]
        self.steps = self.runs["trial"]["steps"]

    def audit(self):
        return retention.audit(self.doc, self.blocks)

    def reject(self, record, key, replacement, reason):
        original = record[key]
        record[key] = replacement
        try:
            with self.subTest(key=key, reason=reason), self.assertRaisesRegex(ValueError, reason):
                self.audit()
        finally:
            record[key] = original

    def test_retention_and_fresh_windows(self):
        report = self.audit()
        self.assertEqual(report["basis"], "assigned")
        self.assertEqual(self.steps[8]["reset"], [2, 1])
        for mode in ("off", "on"):
            runs = report["loads"][mode]["runs"]
            steps = runs["trial"]["steps"]
            self.assertEqual([s["selected"] for s in steps], "RR RF RF RF RF FR FR FR RR RF".split())
            self.assertEqual([s["after"] for s in steps], [[1, 2]] * 4 + [[2, 1]] * 4 + [[1, 2]] * 2)
            self.assertEqual(steps[8]["before"], [0, 0])
            for name, body, retries, total in (("FF", 480, 0, 853), ("FR", 352, 0, 861),
                                               ("RF", 356, 1, 857), ("RR", 228, 1, 865),
                                               ("trial", 326, 1, 863)):
                run = runs[name]
                self.assertEqual((run["body"], run["retries"], run["publications"]),
                                 (body, retries, 60))
                self.assertEqual(run["total"], total + (60 if mode == "on" else 0))
                self.assertEqual(run["total"], body + sum(run["charges"].values()))
                self.assertEqual(run["charges"]["reset"], 3 if name == "trial" else 1)
                self.assertIsNone(run["peak_ram"])
                if mode == "on":
                    self.assertEqual(run["minus_off"], 60)
                for i, step in enumerate(run["steps"]):
                    self.assertEqual(step["counts"], steps[i]["counts"])
            self.assertEqual(steps[0]["counts"], dict(A=[1, 0, 1], B=[1, 0, 1]))
            self.assertEqual(steps[4]["counts"], dict(A=[1, 0, 1], B=[1, 1, 0]))
        for original, replay in zip(self.steps[:2], self.steps[8:]):
            self.assertEqual(original["rows"], replay["rows"])
        self.reject(self.steps[1]["rows"][0], "before", [10, 128, 1], "prior job state")

    def test_no_shared_slot_lookahead_or_stale_reset(self):
        self.reject(self.steps[1], "before", [2, 1], "prior preferences")
        self.reject(self.steps[1], "after", [2, 2], "next preferences")
        self.reject(self.steps[4], "selected", "FR", "selection")
        self.reject(self.steps[4], "rows", self.runs["FR"]["steps"][4]["rows"], "prior job state")
        self.reject(self.steps[7], "reset", [2, 1], "reset event")
        self.reject(self.steps[8], "reset", None, "reset event")
        self.reject(self.steps[8], "reset", [1, 2], "reset event")
        self.reject(self.steps[8], "before", [2, 1], "prior preferences")
        self.reject(self.steps[8], "selected", "FR", "selection")
        self.reject(self.steps[9], "before", [True, 2], "prior preferences")
        self.reject(self.runs["RF"]["steps"][1], "after", [1, 2], "next preferences")

    def test_pinned_session_and_block_contract(self):
        self.reject(self.doc, "basis", "proved", "cost basis")
        self.reject(self.doc, "work", self.doc["work"][::-1], "pinned workload")
        self.reject(self.runs["trial"], "steps", self.steps[:-1], "invocation count")
        self.reject(self.steps[1], "id", 1, "invocation id")
        self.reject(self.steps[0], "id", True, "invocation id")
        for live, fuel in ((True, 2), (False, 1)):
            self.reject(self.runs["trial"], "call", [self.doc["single"], live, fuel], "fresh single")
        elf = bytearray.fromhex(self.doc["elf"])
        elf[186] = 133
        self.reject(self.doc, "elf", elf.hex(), "stale threshold")
        self.doc["work"][0][1][0][0] += 1
        with self.assertRaisesRegex(ValueError, "pinned workload"):
            self.audit()

    def test_veto_and_single_publication(self):
        row = self.steps[2]["rows"][2]
        self.assertEqual(row["before"], [8, 2, 1])
        self.assertEqual([a[3] for a in row["attempts"]], [1, 0])
        self.reject(row, "commit", row["commit"] * 2, "publication")
        self.reject(row, "veto", False, "stale veto")
        self.reject(row, "attempts", row["attempts"][:1], "private attempts")
        self.reject(row, "commit", [["A", 9, "slide", 0, 0]], "publication")
        row["attempts"][1][1][-1][0] = 8
        with self.assertRaisesRegex(ValueError, "private attempts"):
            self.audit()

    def test_charges_cannot_disappear_at_reset_or_retry(self):
        for i, key in ((0, "startup"), (1, "selection"), (2, "recovery"), (5, "reuse"),
                       (8, "reset"), (9, "dispatch"), (9, "check")):
            cost = self.steps[i]["instructions"]
            changed = dict(cost, **{key: 0}, other=cost["other"] + cost[key])
            self.reject(self.steps[i], "instructions", changed, key + " charge")
        cost = self.steps[2]["instructions"]
        self.reject(cost, "total", cost["total"] - 8, "instruction total")
        self.reject(cost, "recovery", True, "recovery")
        self.reject(self.steps[8]["instructions"], "cumulative", 89, "instruction prefix")
        self.reject(self.steps[0]["instructions"], "monitor", 1, "monitor charge")
        self.reject(self.doc["loads"]["on"]["runs"]["RR"]["steps"][9]["instructions"],
                    "monitor", 0, "monitor charge")

    def test_best_fixed_over_whole_prefix(self):
        runs = self.audit()["loads"]["off"]["runs"]
        trial = runs["trial"]["steps"]
        self.assertEqual([s["minus_best"] for s in trial], [6, 8, 10, 12, 14, 12, 10, 8, 12, 10])
        self.assertEqual(trial[0]["best_fixed"], ["RF"])
        self.assertEqual(trial[2]["best_fixed"], ["FF", "RF"])
        self.assertEqual(trial[7]["best_fixed"], ["FF", "FR"])
        self.assertEqual(trial[7]["total"] - runs["FF"]["steps"][7]["total"], -2)
        # Change one assigned overhead. Preserve ties and negative differences.
        for saving in (10, 1):
            cost = self.steps[-1]["instructions"]
            for key in ("other", "total", "cumulative"):
                cost[key] -= saving
            self.assertEqual(self.audit()["loads"]["off"]["runs"]["trial"]["minus_best"],
                             0 if saving == 10 else -1)

    def test_persistent_bytes_alignment_and_shortfall(self):
        for budget in (369, 370, 403, 404):
            self.doc["sram"]["budget"] = budget
            report = self.audit()
            self.assertEqual(report["layout"]["flash_reserved"], 144)
            for mode, reserved, gaps in (("off", 370, 0), ("on", 404, 2)):
                load = report["loads"][mode]
                self.assertEqual((load["preferences"], load["gaps"], load["reserved"]), (2, gaps, reserved))
                self.assertEqual((load["remaining"], load["fits"]), (budget - reserved, budget >= reserved))
        base = self.doc["windows"][1]
        self.reject(self.doc, "preferences", [base, base + 1], "preferences allocation")
        self.reject(self.doc, "preferences", [base + 1, base + 3], "preferences allocation")
        self.reject(self.doc, "preferences", [base - 2, base], "overlapping")
        self.reject(self.doc, "preferences", [base + 4, base + 6], "overlapping")
        self.doc["loads"]["on"]["runs"]["RF"]["peak_ram"] = 405
        self.assertFalse(self.audit()["loads"]["on"]["fits"])
        self.doc["flash"]["budget"] = 143
        self.assertFalse(self.audit()["loads"]["off"]["fits"])

    def test_retention_cli(self):
        cmd = [sys.executable, "-B", retention.__file__]
        sample = subprocess.run([*cmd, "--sample"], capture_output=True, timeout=35, check=True)
        self.assertLess(len(sample.stdout), footprint.MAX_INPUT)
        result = subprocess.run(cmd, input=sample.stdout, capture_output=True, timeout=35, check=True)
        self.assertEqual(json.loads(result.stdout), self.audit())
        self.doc["sram"]["budget"] -= 1
        result = subprocess.run(cmd, input=json.dumps(self.doc).encode(), capture_output=True, timeout=35)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(json.loads(result.stdout), self.audit())
        self.steps[8]["before"] = [2, 1]
        result = subprocess.run(cmd, input=json.dumps(self.doc).encode(), capture_output=True, timeout=35)
        self.assertEqual((result.returncode, result.stdout), (2, b""))
        self.assertIn(b"prior preferences", result.stderr)


class ZeroBoundaryChecks(unittest.TestCase):
    def test_empty_segments(self):
        fixture = json.loads((watris.HERE / "zero-boundary.json").read_bytes())
        self.assertEqual(fixture["limits"], {
            "memory_bytes": 16, "max_field": 32, "timeout_seconds": 10})
        rows = fixture["cases"]
        self.assertEqual(len(rows), 10)
        def export_rows(key):
            return subprocess.run(
                ["lean", "-DwarningAsError=true", "--run", watris.HERE / "ZeroBoundary.lean", key],
                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, timeout=10)

        key = "".join("1" if row[1] else "0" for row in rows)
        run = export_rows(key)
        self.assertEqual(run.returncode, 0)
        self.assertEqual(run.stdout, "".join(row[0] + "\n" for row in rows).encode("ascii"))
        # The second row would lose an initialization trap if accepted.
        wrong = export_rows(key[:1] + "1" + key[2:])
        self.assertEqual((wrong.returncode, wrong.stdout), (2, b""))

        # Evaluate ordered writes directly. Python slices alone silently clip
        # out-of-bounds writes, including empty ones past the end of RAM.
        def initialize(*writes):
            ram = bytearray(16)
            for offset, length, value in writes:
                if length > len(ram) - offset:
                    return "trap", bytes(ram)
                ram[offset:offset + length] = bytes([value]) * length
            return "done", bytes(ram)

        def expected(status, fives):
            return status, bytes(5 if i in fives else 0 for i in range(16))

        for line, eligible, src, before, dst, after in rows:
            with self.subTest(row=line):
                fields = list(map(int, line.split(" ")))
                self.assertTrue(all(0 <= n <= 32 for n in fields))
                a, b, c, d, zero, fresh, clean, indexed = fields
                self.assertEqual((zero, clean), (1, 1))
                self.assertIn(fresh, (0, 1))
                self.assertIn(indexed, (0, 1))
                prior = (a, b, 5)
                source = initialize(prior, (c, d, 0))
                elided = initialize(prior)
                self.assertEqual(source, expected(src, before))
                self.assertEqual(elided, expected(dst, after))
                self.assertIs(eligible, fresh == 1 and indexed == 0 and
                              source[0] == "done" and source == elided)


class OrderedZeroChecks(unittest.TestCase):
    def test_ordered_writes(self):
        spec = json.loads((watris.HERE / "ordered-zero.json").read_bytes())
        self.assertEqual(spec["limits"], {
            "memory_bytes": 16, "timeout_seconds": 10, "max_payload_bytes": 5,
            "zero_offset_length": [4, 4]})
        self.assertEqual(spec["watris"], {
            "memory_bytes": 65536, "fresh_zero": True,
            "prior_offset_length": [[6560, 169], [6736, 56]], "zero_offset_length": [6800, 272]})
        command = ["lean", "-DwarningAsError=true", "--run", watris.HERE / "OrderedZero.lean"]
        result = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                timeout=10, check=True)
        lines = result.stdout.splitlines()
        self.assertEqual(len(lines), 10)

        # Independent forward interpreter. Check the whole span before
        # writing any byte, even if the span has length zero.
        def initialize(seed, writes):
            ram = bytearray(16)
            ram[7] = seed
            for start, payload in writes:
                if start + len(payload) > len(ram):
                    return ["trap", list(ram)]
                for i, value in enumerate(payload, start):
                    ram[i] = value
            return ["done", list(ram)]

        for row, line in zip(spec["cases"], lines, strict=True):
            with self.subTest(row=row):
                first, a, second, b, seed, same, status, changed = row
                self.assertTrue(0 <= first <= 17 and 0 <= second <= 17)
                self.assertLessEqual(max(len(a), len(b)), 5)
                prior = [(first, a), (second, b)]
                src = initialize(seed, prior + [(4, bytes(4))])
                dst = initialize(seed, prior)
                self.assertEqual((src[0], dst[0]), (status, status))
                self.assertEqual([i for i in range(16) if src[1][i] != dst[1][i]], changed)
                self.assertIs(same, src[0] == "done" and src == dst)
                observed = json.loads(line)
                self.assertIs(observed[5], same)
                self.assertEqual(observed, [*row[:6], src, dst])

        extra = subprocess.run([*command, "extra"], stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, timeout=10)
        self.assertEqual((extra.returncode, extra.stdout), (2, b""))


class WatrisChecks(unittest.TestCase):
    def controls(self, *args):
        subprocess.run(["node", "--max-old-space-size=64", watris.HERE / "watris.test.mjs",
                        *args], timeout=10, check=True,
                       env={"PATH": os.environ["PATH"],
                            "SLOPROVE_WASM_FIXTURES": str(watris.fixtures())})

    def test_host_and_admission(self):
        self.controls()

    def launch(self, directory, *args):
        return subprocess.run([sys.executable, "-B", watris.__file__, *args],
                              env=dict(os.environ, SLOPROVE_WASM_FIXTURES=str(directory)),
                              capture_output=True, timeout=15)

    def test_fail_closed(self):
        for args in ([], ["--fresh-zero", "--fresh-zero"], ["--fresh-zero=false"]):
            result = self.launch(watris.HERE, *args)
            self.assertEqual((result.returncode, result.stdout), (2, b""))
        result = self.launch(watris.HERE, "--fresh-zero")
        self.assertEqual((result.returncode, result.stdout), (1, b""))
        with patch.object(watris.subprocess, "run",
                          side_effect=subprocess.TimeoutExpired("node", 10)) as child:
            with patch("sys.stderr"):
                self.assertEqual(watris.main(["--fresh-zero"]), 1)
            self.assertEqual(child.call_args.kwargs["timeout"], 10)

    def test_four_pinned_runs(self):
        directory = watris.fixtures()
        if not directory.exists() and not os.environ.get("SLOPROVE_WASM_FIXTURES"):
            self.skipTest("optional Watris fixtures absent")
        self.controls("--pins")
        expected = (watris.HERE / "watris.json").read_bytes()
        for _ in range(2):
            result = self.launch(directory, "--fresh-zero")
            self.assertEqual((result.returncode, result.stderr), (0, b""))
            self.assertEqual(result.stdout, expected)

        # Independent fixed-layout checks, valid only for these exact pins.
        def read(name):
            with (directory / (name + ".wasm")).open("rb") as f:
                return f.read(2988)

        original, pilot, normal, binaryen = map(read, watris.NAMES)
        # Data section length and count, followed by two unchanged entries.
        self.assertEqual(original[2391:2395].hex(), "0b860403")
        self.assertEqual(pilot[2391:2395].hex(), "0bef0102")
        self.assertTrue(original[:2391] == pilot[:2391])
        self.assertTrue(original[2395:2633] == pilot[2395:2633])
        # OrderedZero.watris_ranges assumes active memory 0, constant
        # offsets 6560 and 6736 with 169 and 56 payload bytes respectively.
        self.assertEqual(original[2395:2402].hex(), "0041a0330ba901")
        self.assertEqual(original[2571:2577].hex(), "0041d0340b38")
        # Active memory 0, i32.const 6800, end, length 272.
        self.assertEqual(original[2633:2640].hex(), "004190350b9002")
        self.assertTrue(original[2640:2912] == bytes(272))
        self.assertTrue(original[2912:] == pilot[2633:])
        # Binaryen saves seven code bytes and trims two trailing zeros.
        self.assertTrue(original[:173] == normal[:173])
        self.assertEqual(original[173:176].hex(), "0aa711")
        self.assertEqual(normal[173:176].hex(), "0aa011")
        self.assertTrue(original[2391:] == normal[2384:])
        self.assertTrue(normal[:2384] == binaryen[:2384])
        self.assertEqual((original[2570], original[2632]), (0, 0))
        self.assertTrue(original[2402:2570] == binaryen[2395:2563])
        self.assertTrue(original[2577:2632] == binaryen[2569:2624])
        self.assertTrue(original[2912:] == binaryen[2624:])


class StockfishChecks(unittest.TestCase):
    def setUp(self):
        self.raw = Path(stockfish.__file__).with_name("synthetic.json").read_bytes()
        self.doc = json.loads(self.raw)

    def rejected(self, data, correct=None):
        raw = data if isinstance(data, bytes) else json.dumps(data).encode()
        report = stockfish.check(raw)
        self.assertEqual(report["status"], "failed")
        self.assertIs(report["correct"], correct)
        self.assertEqual(report["metrics"], {})
        self.assertNotIn("cases", report)
        return report

    def test_public_totals(self):
        self.assertEqual(self.doc["source"], "synthetic")
        for source in ("synthetic", "recorded"):
            raw = json.dumps(dict(self.doc, source=source)).encode()
            report = stockfish.check(raw)
            self.assertEqual(report["schema"], "sloprove-bench-v1")
            self.assertEqual(report["workload"], "stockfish-perft-v1")
            self.assertEqual(report["variant"], "reference")
            self.assertEqual(report["source"], source)
            self.assertEqual(report["status"], "fixture")
            self.assertIs(report["correct"], True)
            self.assertEqual(report["metrics"], {})
            self.assertEqual([(r["depth"], r["nodes"]) for r in report["cases"]],
                             [(7, 3195901860), (5, 193690690), (7, 178633661)])

    def test_one_node_mismatch_and_swapped_totals(self):
        for i, count in enumerate((3195901860, 193690690, 178633661)):
            for delta in (-1, 1):
                doc = json.loads(self.raw)
                doc["cases"][i]["result"] = f"Nodes searched: {count + delta}"
                self.assertEqual(self.rejected(doc, False)["index"], i)
        a, b, c = self.doc["cases"]
        a["result"], b["result"] = b["result"], a["result"]
        self.rejected(self.doc, False)
        del c["result"]
        self.rejected(self.doc)

    def test_configuration_and_completion(self):
        for key in self.doc:
            self.rejected({k: v for k, v in self.doc.items() if k != key})
        for key, value in (("engine", "Stockfish 17.10"), ("threads", 2),
                           ("threads", True), ("threads", 1.0), ("chess960", True),
                           ("chess960", 0), ("exit_code", 1), ("exit_code", False),
                           ("source", "measured"), ("source", "unavailable"), ("nps", 1)):
            self.rejected(dict(self.doc, **{key: value}))

    def test_case_binding(self):
        a, b, c = self.doc["cases"]
        for rows in ([a, b], [a, b, c, c], [a, b, b], [c, b, a], None):
            self.rejected(dict(self.doc, cases=rows))
        for change in (dict(position=b["position"] + " 0 1"), dict(depth=6),
                       dict(depth=5.0), dict(extra=0), dict(result=193690690)):
            self.rejected(dict(self.doc, cases=[a, dict(b, **change), c]))

    def test_exact_unsigned_summary(self):
        row = self.doc["cases"][0]
        line = row["result"]
        for bad in ("", line + "\n", line + "\n" + line, "info " + line,
                    line + " nps", "Nodes searched: 03195901860", "Nodes searched: -1",
                    "Nodes searched: ３１９５９０１８６０", f"Nodes searched: {2**64}"):
            row["result"] = bad
            self.rejected(self.doc)
        for count in (0, 31959018600, 2**64 - 1):
            row["result"] = f"Nodes searched: {count}"
            self.rejected(self.doc, False)

    def test_json_and_resource_limits(self):
        full = self.raw.ljust(4096)
        self.assertEqual(stockfish.check(full), stockfish.check(self.raw))
        for bad in (b"", b"\xff", b"null", b"[]", b"[" * 1500 + b"]" * 1500,
                    full + b" ", self.raw + b"{}", self.raw[:-8],
                    self.raw.replace(b'"threads":', b'"threads":2,"threads":'),
                    self.raw.replace(b'"result":', b'"result":"","result":')):
            self.rejected(bad)

    def test_cli(self):
        cmd = [sys.executable, "-B", stockfish.__file__]
        for raw, code, status, correct in (
                (self.raw, 0, "fixture", True),
                (b'{"source":"unavailable"}', 0, "skipped", None),
                (self.raw.replace(b"178633661", b"178633660"), 1, "failed", False),
                (b"", 2, "failed", None),
                (self.raw.ljust(4097), 2, "failed", None)):
            run = subprocess.run(cmd, input=raw, capture_output=True, timeout=10)
            self.assertEqual((run.returncode, run.stderr), (code, b""))
            report = json.loads(run.stdout)
            self.assertEqual(report, stockfish.check(raw))
            self.assertEqual(report["status"], status)
            self.assertIs(report["correct"], correct)
            self.assertEqual(report["metrics"], {})
        run = subprocess.run([*cmd, "--run"], input=self.raw, capture_output=True, timeout=10)
        self.assertEqual((run.returncode, run.stdout), (2, b""))


class ReplayChecks(unittest.TestCase):
    def setUp(self):
        self.raw = Path(replay.__file__).with_name("replay-synthetic.json").read_bytes()
        self.doc = json.loads(self.raw)
        self.lines = self.doc["diagnostics"]
        self.reference = replay.REFERENCE.read_bytes()
        self.manifest = json.loads(self.reference)

    def rejected(self, doc, correct=None, **kwargs):
        raw = doc if isinstance(doc, bytes) else json.dumps(doc).encode()
        report = replay.check(raw, **kwargs)
        self.assertEqual(report["status"], "failed")
        self.assertIs(report["correct"], correct)
        self.assertEqual(report["metrics"], {})
        self.assertTrue({"full_hash_turns", "final", "last_turn"}.isdisjoint(report))
        return report

    def test_frozen_sequence(self):
        report = replay.check(self.raw)
        self.assertEqual(report["schema"], "sloprove-bench-v1")
        self.assertEqual(report["workload"], "0ad-replay-v1")
        self.assertEqual(report["variant"], "reference")
        self.assertEqual(report["status"], "fixture")
        self.assertIs(report["correct"], True)
        self.assertEqual(report["metrics"], {})
        self.assertEqual(report["source"], "synthetic")
        self.assertEqual(report["full_hash_turns"], [0, 19, 39])
        self.assertEqual(report["last_turn"], 40)
        self.assertEqual(report["final"], "abcdef0123456789abcdef0123456789")
        for key in ("engine_revision", "mods", "replay_sha256"):
            self.assertEqual(report[key], self.doc[key])

    def test_all_single_hex_changes(self):
        # Even an "ok" message must agree with the independent manifest.
        for index, turn in ((1, 0), (21, 19), (42, 39), (44, None)):
            line = self.lines[index]
            original = line.removeprefix("hash ok (").removesuffix(")").removeprefix("# Final state: ")
            self.assertEqual(len(original), 32)
            for i, old in enumerate(original):
                for digit in "0123456789abcdef":
                    if digit != old:
                        changed = original[:i] + digit + original[i + 1:]
                        self.lines[index] = line.replace(original, changed)
                        result = self.rejected(self.doc, False, reference=self.reference)
                        self.assertEqual(result.get("turn"), turn)
            self.lines[index] = line

    def test_engine_mismatch_and_incomplete_record(self):
        actual, expected = "a" * 32, "2" * 32
        middle = self.lines.index(f"hash ok ({expected})")
        for bad in (f"hash MISMATCH ({expected} != {actual})",
                    f"hash MISMATCH ({expected} != {expected})",
                    f"hash-quick ok ({expected})", f"hash ok ({expected})\n",
                    f"hash ok ({'A' * 32})", f"hash ok ({expected[:-1]})", None):
            self.lines[middle] = bad
            self.rejected(self.doc)
        self.lines[middle] = f"hash MISMATCH ({actual} != {expected})"
        self.assertEqual(self.rejected(self.doc, False)["turn"], 19)
        self.lines[1] = f"hash ok ({actual})"
        self.assertEqual(self.rejected(self.doc, False)["turn"], 0)
        self.lines[-1] += " extra"
        self.rejected(self.doc)

    def test_missing_duplicate_and_out_of_order(self):
        rows = self.lines
        self.assertEqual(len(rows), 45)
        for i in range(len(rows)):
            self.rejected(dict(self.doc, diagnostics=rows[:i] + rows[i + 1:]))
            self.rejected(dict(self.doc, diagnostics=rows[:i + 1] + rows[i:]))
            if i:
                swapped = rows.copy()
                swapped[i - 1], swapped[i] = swapped[i], swapped[i - 1]
                self.rejected(dict(self.doc, diagnostics=swapped))
        self.rejected(dict(self.doc, diagnostics=rows[-1:]))
        self.rejected(dict(self.doc, diagnostics=None))
        for marker in ("Turn 01 (200)...", "Turn 2 (200)...", "Turn 1 (201)..."):
            rows[2] = marker
            self.rejected(self.doc)

    def test_configuration_and_completion(self):
        for key in self.doc:
            self.rejected({k: v for k, v in self.doc.items() if k != key})
        for key, value in (("source", "recorded"), ("source", "unavailable"),
                           ("engine_revision", "synthetic-0ad-v2"), ("replay_sha256", "a" * 64),
                           ("mods", self.doc["mods"][::-1]), ("exit_code", False),
                           ("exit_code", 0.0), ("exit_code", 1), ("reference", self.manifest),
                           ("fps", 120)):
            self.rejected(dict(self.doc, **{key: value}))

    def test_reference_binding_and_limits(self):
        a, b, c = self.manifest["checkpoints"]
        for rows in ([], [a, c], [a, a, c], [a, c, b], [[False, a[1]], b, c],
                     [a, [20, b[1]], c], [a, b, [41, c[1]]], [a, b, [39, ""]]):
            ref = dict(self.manifest, checkpoints=rows)
            self.rejected(self.raw, reference=json.dumps(ref).encode())
        for change in (dict(last_turn=8192), dict(turn_length=0), dict(final=""),
                       dict(mods=["mod@1", "mod@2"]), dict(replay_sha256=""), dict(extra=0)):
            ref = dict(self.manifest, **change)
            self.rejected(self.raw, reference=json.dumps(ref).encode())
        full = self.reference.ljust(32768)
        self.assertEqual(replay.check(self.raw, reference=full), replay.check(self.raw))
        for ref in (full + b" ", b"", b'{"mods":[],"mods":[]}'):
            self.rejected(self.raw, reference=ref)

    def test_recorded_requires_separate_reference(self):
        # Exercise the external caller interface with invented data only.
        binding = dict(source="recorded", engine_revision="mock-v2", mods=["mock@2"])
        raw = json.dumps(dict(self.doc, **binding)).encode()
        self.rejected(raw)
        ref = json.dumps(dict(self.manifest, **binding)).encode()
        result = replay.check(raw, reference=ref)
        self.assertEqual(result["status"], "fixture")
        self.assertIs(result["correct"], True)
        self.assertEqual(result["metrics"], {})

    def test_json_limits_and_cli(self):
        full = self.raw.ljust(262144)
        self.assertEqual(replay.check(full), replay.check(self.raw))
        for raw in (b"\xff", b"null", b"[" * 1500 + b"]" * 1500, self.raw + b"{}",
                    self.raw.replace(b'"exit_code":', b'"exit_code":1,"exit_code":')):
            self.rejected(raw)
        cmd = [sys.executable, "-B", replay.__file__]
        for raw, code, status, correct in (
                (self.raw, 0, "fixture", True),
                (b'{"source":"unavailable"}', 0, "skipped", None),
                (self.raw.replace(b"2" * 32, b"f" * 32), 1, "failed", False),
                (self.raw.replace(b"hash ok", b"hash-quick ok"), 2, "failed", None),
                (b"", 2, "failed", None), (full + b" ", 2, "failed", None)):
            run = subprocess.run(cmd, input=raw, capture_output=True, timeout=10)
            self.assertEqual((run.returncode, run.stderr), (code, b""))
            result = json.loads(run.stdout)
            self.assertEqual(result, replay.check(raw))
            self.assertEqual(result["status"], status)
            self.assertIs(result["correct"], correct)
            self.assertEqual(result["metrics"], {})
        run = subprocess.run([*cmd, "--run"], input=self.raw, capture_output=True, timeout=10)
        self.assertEqual((run.returncode, run.stdout), (2, b""))


class SuperTuxKartChecks(unittest.TestCase):
    def setUp(self):
        self.raw = Path(supertuxkart.__file__).with_name("supertuxkart-synthetic.json").read_bytes()
        self.doc = json.loads(self.raw)
        self.lines = self.doc["cpu_0"]

    def checked(self, data, status="failed"):
        raw = data if isinstance(data, bytes) else json.dumps(data).encode()
        result = supertuxkart.check(raw)
        self.assertEqual(result["schema"], "sloprove-bench-v1")
        self.assertEqual(result["workload"], "supertuxkart-frames-v1")
        self.assertEqual(result["variant"], "reference")
        self.assertEqual(result["status"], status)
        self.assertIsNone(result["correct"])
        self.assertEqual(result["metrics"], {})
        self.assertIs(result["comparable"], False)
        if status != "fixture":
            self.assertNotIn("diagnostics", result)
        return result

    def profile(self, durations, slow):
        lines = self.lines[:2] + [f"{us}, 0," for us in durations]
        totals = [self.doc["perf_totals"][0], f"{len(durations)}, {sum(durations) // 1000},"]
        return dict(self.doc, cpu_0=lines, perf_totals=totals, perf_slow=f"60, {slow},")

    def test_public_sample(self):
        expected = dict(frames=100, total_ms=1701, slow_at_60_fps=2, p99_us=33000, max_us=100000)
        result = self.checked(self.raw, "fixture")
        self.assertEqual(result["source"], "synthetic")
        self.assertEqual(result["diagnostics"], expected)
        self.lines[2:] = reversed(self.lines[2:])
        self.assertEqual(self.checked(self.doc, "fixture"), result)

    def test_empirical_coverage_and_rounding(self):
        for n in (1, 2, 98, 99, 100, 101, 199, 200, 201):
            values = list(range(n, 0, -1))
            p99 = self.checked(self.profile(values, 0), "fixture")["diagnostics"]["p99_us"]
            self.assertIn(p99, values)
            self.assertLess(100 * sum(x < p99 for x in values), 99 * n)
            self.assertGreaterEqual(100 * sum(x <= p99 for x in values), 99 * n)
        doc = self.profile([16666, 16667, 999], 1)
        self.assertEqual(self.checked(doc, "fixture")["diagnostics"]["total_ms"], 34)
        self.checked(dict(doc, perf_slow="60, 2,"))

    def test_independent_report_checks(self):
        header, row = self.doc["perf_totals"]
        for totals in ([], [header], [header, row, row], [header, "99, 1701,"],
                       [header, "100, 1700,"], [header, "100, 1701"], ["", row]):
            self.checked(dict(self.doc, perf_totals=totals))
        for bad in ("30, 2,", "60, 02,", "60, 2, 0,", None):
            self.checked(dict(self.doc, perf_slow=bad))
        # Same frame count and total, but a third slow frame.
        self.lines[2:4] = ["17000, 1000,", "15000, 1001,"]
        self.assertEqual(self.checked(self.doc)["reason"], "invalid slow frame count")
        # Even all three aggregates cannot bind the tail distribution.
        self.lines[-2:] = ["32000, 2000,", "101000, 3000,"]
        self.lines[2:4] = ["16000, 1000,", "16000, 1001,"]
        self.assertEqual(self.checked(self.doc, "fixture")["diagnostics"]["p99_us"], 32000)

    def test_missing_duplicate_and_malformed_rows(self):
        for i in range(len(self.lines)):
            self.checked(dict(self.doc, cpu_0=self.lines[:i] + self.lines[i + 1:]))
            self.checked(dict(self.doc, cpu_0=self.lines[:i + 1] + self.lines[i:]))
        self.checked(self.profile([], 0))
        for bad in (None, ["0, 0,"], [self.lines[0].replace("Main loop", "GPU")] + self.lines[1:]):
            self.checked(dict(self.doc, cpu_0=bad))
        for bad in ("0, 0,", "-1, 0,", "016000, 0,", "１６０００, 0,", "16000, 0,\n",
                    "16000, 16001,", "16000,", "16000, 1, 2,", "16000.0, 0,", 16000, None):
            self.lines[2] = bad
            self.checked(self.doc)

    def test_bounds_and_identity(self):
        for field in self.doc:
            self.checked({k: v for k, v in self.doc.items() if k != field})
        for key, value in (("source", "recorded"), ("source", "unavailable"), ("metrics", {}),
                           ("engine", "SuperTuxKart 1.4"), ("replay", "unknown"),
                           ("exit_code", 1), ("exit_code", False), ("exit_code", 0.0)):
            self.checked(dict(self.doc, **{key: value}))
        self.checked(self.profile([2**31 - 1], 1), "fixture")
        self.checked(self.profile([2**31], 1))
        self.checked(self.profile([2**31 - 1, 1], 1))
        self.checked(self.profile([1] * 59998, 0), "fixture")
        self.checked(self.profile([1] * 59999, 0))
        for raw in (b"", b"[]", b"\xff", b"[" * 2000 + b"]" * 2000, self.raw + b"{}",
                    b'{"source":"synthetic",' + self.raw[1:]):
            self.checked(raw)

    def test_cli(self):
        full = self.raw.ljust(1048576)
        cmd = [sys.executable, "-B", supertuxkart.__file__]
        for raw, code, status in (
                (full, 0, "fixture"), (b'{"source":"unavailable"}', 0, "skipped"),
                (json.dumps(dict(self.doc, cpu_0=self.lines[:-1])).encode(), 2, "failed"),
                (full + b" ", 2, "failed"), (b"", 2, "failed")):
            run = subprocess.run(cmd, input=raw, capture_output=True, timeout=10)
            self.assertEqual((run.returncode, run.stderr), (code, b""))
            self.assertEqual(json.loads(run.stdout), self.checked(raw, status))
        run = subprocess.run([*cmd, "--run"], input=self.raw, capture_output=True, timeout=10)
        self.assertEqual((run.returncode, run.stdout), (2, b""))


if __name__ == "__main__":
    unittest.main(verbosity=2)
