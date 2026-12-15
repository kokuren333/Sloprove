"""Emit portable JSON, an offline tile preview or a restored GBA PNG on stdout."""

import argparse
from base64 import b64encode
import json
from pathlib import Path
import sys

from bridge import BITS, GBA_OBJ_SIZES, MAX_INPUT, Image, convert, decode, indexed_png, restore_gba


def demo():
    """An original four-point star with a hollow diamond at the center."""
    def pixel(x, y):
        a, b = sorted((abs(2 * x - 23), abs(2 * y - 23)))
        if a == b == 15:
            return 3
        if 3 * a + b > 24 or a + b <= 4:
            return 0
        if a + b <= 8:
            return 3
        return 1 if (x < 12) == (y < 12) else 2

    colors = bytes.fromhex("000000 4263ff 52efce ffde63")
    pixels = bytes(pixel(x, y) for y in range(24) for x in range(24))
    return indexed_png(Image(24, 24, colors, pixels))


def portable(tiles):
    return json.dumps({
        "target": tiles.target, "bpp": BITS[tiles.target],
        "width": tiles.width, "height": tiles.height,
        "transparent_index": 0, "palette_rgb555le": tiles.palette.hex(),
        "tiles": tiles.data.hex(),
    }, separators=(",", ":"))


def preview(tiles):
    image = decode(tiles)
    bits = BITS[tiles.target]
    name = "GBA" if bits == 4 else "GB / GBC"
    palette = "GBA" if bits == 4 else "GBC"
    layout = ""
    if tiles.target == "gba":
        if (image.width, image.height) in GBA_OBJ_SIZES:
            layout = " Fits one GBA OBJ with 1D tile mapping."
        else:
            layout = " Tile sheet only. These dimensions do not fit one GBA OBJ."
    zoom = max(1, 320 // max(image.width, image.height))
    swatches = []
    for i in range(len(image.rgb) // 3):
        color = image.rgb[3 * i:3 * i + 3].hex().upper()
        background = f"background:#{color}" if i else ""
        label = " (clear)" if i == 0 else ""
        swatches.append(f'<li><span style="{background}"></span>{i:02} '
                        f'<b>#{color}{label}</b></li>')

    def url(mime, data):
        return f"data:{mime};base64," + b64encode(data).decode("ascii")

    return f"""<!doctype html>
<html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{name} tile preview</title>
<style>
* {{box-sizing:border-box}}
body {{margin:6vh auto;padding:0 5vw;max-width:920px;color:#e2e9ff;
       background:#101323;font:16px system-ui,sans-serif}}
header,footer {{color:#9daacb;font:14px monospace}}
h1 {{font-size:clamp(24px,5vw,40px);margin:.4em 0 .8em}}
main {{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,320px),1fr));
       gap:2rem;align-items:center}}
figure {{margin:0;display:grid;place-items:center;min-height:360px;border-radius:12px}}
figure,span {{background:repeating-conic-gradient(#252b43 0 25%,#1b2136 0 50%) 0 0/20px 20px}}
img {{image-rendering:pixelated;max-width:100%;height:auto}}
h2 {{font-size:18px;margin:0}}
ul {{list-style:none;padding:0;display:grid;grid-template-columns:repeat(auto-fit,minmax(165px,1fr))}}
li {{display:flex;align-items:center;gap:8px;font:13px monospace;color:#9daacb;padding:5px 0}}
span {{width:24px;height:24px;border-radius:5px;border:1px solid #ffffff35}}
b {{color:#e2e9ff}}
a {{display:inline-block;color:#64f5d6;margin:6px 12px 6px 0;text-underline-offset:4px}}
footer {{border-top:1px solid #343c57;margin-top:2em;padding-top:1em}}
</style>
<header>{name} &nbsp; / &nbsp; {bits} bpp &nbsp; / &nbsp; {len(tiles.data)} tile bytes</header>
<h1>{image.width} &times; {image.height} pixels &middot; {len(image.indices)//64} tiles</h1>
<main><figure><img alt="Decoded tile artwork" width="{zoom * image.width}"
 src="{url('image/png', indexed_png(image))}"></figure>
<section><h2>{palette} palette &middot; RGB555</h2><ul>{''.join(swatches)}</ul>
<a download="tiles.{bits}bpp" href="{url('application/octet-stream', tiles.data)}">Save tiles</a>
<a download="{tiles.target}.pal" href="{url('application/octet-stream', tiles.palette)}">Save palette</a>
</section></main>
<footer>8 &times; 8 tiles in row order. Preview decoded from the packed bytes.
Color values use bit replication.{layout}</footer></html>"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--demo", action="store_true", help="use the built-in star")
    source.add_argument("--png", type=Path, help="indexed PNG or - for stdin, up to 32768 bytes")
    source.add_argument("--json", type=Path,
                        help="GBA bridge JSON or - for stdin, up to 32768 bytes")
    parser.add_argument("--target", choices=BITS, default="gba")
    parser.add_argument("--gba-obj", action="store_true",
                        help="require dimensions for one GBA 4bpp sprite with 1D tile mapping")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--html", action="store_true", help="print offline preview")
    output.add_argument("--emit-png", action="store_true",
                        help="write binary indexed PNG from --json to stdout")
    args = parser.parse_args()
    if args.emit_png and not args.json:
        parser.error("--emit-png requires --json")
    if args.json and args.target != "gba":
        parser.error("--json requires --target gba")
    path = args.json or args.png
    try:
        if args.demo:
            data = demo()
        elif path == Path("-"):
            data = sys.stdin.buffer.read(MAX_INPUT + 1)
        else:
            with path.open("rb") as f:
                data = f.read(MAX_INPUT + 1)
        if args.json:
            tiles, png = restore_gba(data, gba_obj=args.gba_obj)
        else:
            tiles = convert(data, args.target, gba_obj=args.gba_obj)
    except ValueError as error:
        parser.error(str(error))
    except OSError as error:
        kind = "JSON" if args.json else "PNG"
        parser.error(f"cannot read {kind} ({error.strerror})")
    if args.emit_png:
        sys.stdout.buffer.write(png)
    else:
        print(preview(tiles) if args.html else portable(tiles))


if __name__ == "__main__":
    main()
