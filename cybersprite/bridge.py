"""Strict indexed PNG and GBA tile JSON input with lossless conversion."""

import json
import re
import struct
import zlib
from typing import NamedTuple


PNG = b"\x89PNG\r\n\x1a\n"
MAX_INPUT = 32768
BITS = {"gba": 4, "gbc": 2}
# AGB Programming Manual §6.3.3, OBJ shape rows in size-code order.
GBA_OBJ_SIZES = (
    (8, 8), (16, 16), (32, 32), (64, 64),
    (16, 8), (32, 8), (32, 16), (64, 32),
    (8, 16), (8, 32), (16, 32), (32, 64),
)


class Image(NamedTuple):
    width: int
    height: int
    rgb: bytes  # PLTE triples. Only entry zero is transparent.
    indices: bytes


class Tiles(NamedTuple):
    target: str
    width: int
    height: int
    palette: bytes
    data: bytes


def check_dimensions(width, height):
    if any(type(n) is not int or n not in range(8, 129, 8) for n in (width, height)):
        raise ValueError("dimensions must be multiples of 8 from 8 to 128")


def read_png(data: bytes, target: str) -> Image:
    if len(data) > MAX_INPUT:
        raise ValueError("PNG exceeds 32768 bytes")
    if not data.startswith(PNG):
        raise ValueError("expected PNG signature")

    pos = len(PNG)

    def take(kind):
        nonlocal pos
        if data[pos + 4:pos + 8] != kind:
            raise ValueError(f"expected {kind.decode()} chunk")
        size = int.from_bytes(data[pos:pos + 4], "big")
        end = pos + 8 + size
        if end + 4 > len(data):
            raise ValueError("truncated PNG chunk")
        crc = int.from_bytes(data[end:end + 4], "big")
        if zlib.crc32(data[pos + 4:end]) != crc:
            raise ValueError(f"bad {kind.decode()} CRC")
        payload = data[pos + 8:end]
        pos = end + 4
        return payload

    header = take(b"IHDR")
    if header[8:] != bytes((8, 3, 0, 0, 0)):
        raise ValueError("expected noninterlaced 8-bit indexed PNG")
    width, height = struct.unpack(">II", header[:8])
    check_dimensions(width, height)
    rgb = take(b"PLTE")
    limit = 1 << BITS[target]
    if len(rgb) % 3 or not 1 <= len(rgb) // 3 <= limit:
        raise ValueError(f"expected 1..{limit} RGB entries for {target}")
    if take(b"tRNS") != b"\0":
        raise ValueError("tRNS must specify only transparent index zero")
    compressed = take(b"IDAT")
    if take(b"IEND") or pos != len(data):
        raise ValueError("expected empty final IEND")

    stride = width + 1
    size = stride * height
    stream = zlib.decompressobj()
    try:
        raw = stream.decompress(compressed, size + 1)
    except zlib.error as error:
        raise ValueError("invalid zlib stream") from error
    if len(raw) != size or not stream.eof or stream.unused_data:
        raise ValueError("expected one complete IDAT stream of declared size")
    if any(raw[::stride]):
        raise ValueError("only filter 0 is supported")
    indices = b"".join(raw[i + 1:i + stride] for i in range(0, size, stride))
    if max(indices) >= len(rgb) // 3:
        raise ValueError("pixel index outside PLTE")
    return Image(width, height, rgb, indices)


def expand(value):
    return (value << 3) | (value >> 2)


def pack_palette(rgb):
    packed = bytearray()
    for i, (r, g, b) in enumerate(struct.iter_unpack("BBB", rgb)):
        channels = r >> 3, g >> 3, b >> 3
        if tuple(map(expand, channels)) != (r, g, b):
            raise ValueError(f"palette entry {i} cannot roundtrip through RGB555")
        red, green, blue = channels
        packed.extend(struct.pack("<H", red | green << 5 | blue << 10))
    return bytes(packed)


def pack_rows(image, target):
    for top in range(0, image.height, 8):
        for left in range(0, image.width, 8):
            for y in range(top, top + 8):
                start = y * image.width + left
                row = image.indices[start:start + 8]
                if target == "gba":
                    for x in range(0, 8, 2):
                        yield row[x] | row[x + 1] << 4
                else:
                    for plane in (0, 1):
                        yield sum(((p >> plane) & 1) << (7 - x)
                                  for x, p in enumerate(row))


def decode(tiles: Tiles) -> Image:
    """Read validated tiles by pixel address, independently of the encoder."""
    rgb = bytes(expand((word >> shift) & 31)
                for word, in struct.iter_unpack("<H", tiles.palette)
                for shift in (0, 5, 10))
    indices = bytearray()
    for y in range(tiles.height):
        for x in range(tiles.width):
            tile = (y // 8) * (tiles.width // 8) + x // 8
            row = 8 * tile + y % 8
            if tiles.target == "gba":
                pair = tiles.data[row * 4 + (x % 8) // 2]
                indices.append((pair >> (4 * (x % 2))) & 15)
            else:
                mask = 128 >> (x % 8)
                low = bool(tiles.data[row * 2] & mask)
                high = bool(tiles.data[row * 2 + 1] & mask)
                indices.append(low + 2 * high)
    return Image(tiles.width, tiles.height, rgb, bytes(indices))


def convert(data: bytes, target="gba", *, gba_obj=False) -> Tiles:
    if gba_obj and target != "gba":
        raise ValueError("--gba-obj requires --target gba")
    image = read_png(data, target)
    if gba_obj and (image.width, image.height) not in GBA_OBJ_SIZES:
        raise ValueError(f"{image.width}x{image.height} cannot fit one GBA OBJ "
                         "at its original size. Omit --gba-obj to export a tile sheet.")
    tiles = Tiles(target, image.width, image.height, pack_palette(image.rgb),
                  bytes(pack_rows(image, target)))
    if decode(tiles) != image:
        raise ValueError("tile roundtrip mismatch")
    return tiles


def indexed_png(image: Image) -> bytes:
    """Serialize the demo and decoded preview with one stored DEFLATE block."""
    def chunk(name, data):
        return (struct.pack(">I", len(data)) + name + data
                + struct.pack(">I", zlib.crc32(name + data)))

    w = image.width
    header = struct.pack(">IIBBBBB", w, image.height, 8, 3, 0, 0, 0)
    rows = b"".join(b"\0" + image.indices[i:i + w]
                    for i in range(0, len(image.indices), w))
    size = len(rows)  # At most 16512, below the single-block limit.
    stream = (b"\x78\x01\x01" + struct.pack("<HH", size, 65535 - size)
              + rows + struct.pack(">I", zlib.adler32(rows)))
    return (PNG + chunk(b"IHDR", header) + chunk(b"PLTE", image.rgb)
            + chunk(b"tRNS", b"\0") + chunk(b"IDAT", stream) + chunk(b"IEND", b""))


def _unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate JSON field")
    return fields


def _hex_bytes(fields, key):
    value = fields[key]
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]+", value) or len(value) % 2:
        raise ValueError(f"{key} must contain lowercase hex byte pairs")
    return bytes.fromhex(value)


def restore_gba(data: bytes, *, gba_obj=False):
    """Return validated bridge tiles and their byte-checked indexed PNG."""
    if len(data) > MAX_INPUT:
        raise ValueError("JSON exceeds 32768 bytes")
    try:
        fields = json.loads(data.decode("utf-8"), object_pairs_hook=_unique_fields)
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError) as error:
        raise ValueError("invalid UTF-8 JSON document") from error
    keys = {"target", "bpp", "width", "height", "transparent_index", "palette_rgb555le", "tiles"}
    if not isinstance(fields, dict) or fields.keys() != keys:
        raise ValueError("expected exactly the seven bridge JSON fields")
    if fields["target"] != "gba" or type(fields["bpp"]) is not int or fields["bpp"] != 4:
        raise ValueError("expected target gba and integer bpp 4")
    if type(fields["transparent_index"]) is not int or fields["transparent_index"] != 0:
        raise ValueError("expected transparent_index 0")
    width, height = fields["width"], fields["height"]
    check_dimensions(width, height)
    palette = _hex_bytes(fields, "palette_rgb555le")
    if len(palette) % 2 or not 2 <= len(palette) <= 32:
        raise ValueError("expected 1..16 complete RGB555 words")
    if any(high & 0x80 for high in palette[1::2]):
        raise ValueError("RGB555 bit 15 must be clear")
    packed = _hex_bytes(fields, "tiles")
    size = width * height // 2
    if len(packed) != size:
        raise ValueError(f"expected exactly {size} tile bytes")
    count = len(palette) // 2
    if any((pair & 15) >= count or (pair >> 4) >= count for pair in packed):
        raise ValueError("pixel index outside declared palette")

    tiles = Tiles("gba", width, height, palette, packed)
    png = indexed_png(decode(tiles))
    if convert(png, gba_obj=gba_obj) != tiles:
        raise ValueError("GBA JSON roundtrip mismatch")
    return tiles, png
