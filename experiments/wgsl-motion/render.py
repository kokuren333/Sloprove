#!/usr/bin/env python3
"""Build one standalone fixture page; never open or overwrite an existing file."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WGSL_SHA = "ef0657d5f0005e5bce37e08e5b35d6304b597d7b6ca246bc7b7666e0d2bdde22"


def render_page(out):
    shader = (ROOT / "tick.wgsl").read_bytes()
    script = (ROOT / "webgpu.js").read_bytes()
    template = (ROOT / "template.html").read_bytes()
    if sha256(shader).hexdigest() != WGSL_SHA:
        raise ValueError("unexpected shader bytes")
    for token, payload in ((b"<!-- INLINE_WGSL -->", shader), (b"/* INLINE_JS */", script)):
        if template.count(token) != 1 or b"</script" in payload.lower():
            raise ValueError("bad embedded source")
        template = template.replace(token, payload, 1)
    with Path(out).open("xb") as f:
        f.write(template)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    render_page(args.output)
