#!/usr/bin/env python3
"""Optional Linux-only offline diagnostic with known Chrome for Testing."""
from argparse import ArgumentParser
import ctypes
import errno
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "chrome-headless-shell": "b133931445d6038cf0a929f82b9b8f10b67904366df54d294c09affcdd0bda61",
    "libvk_swiftshader.so": "115f90e0c1d4e5749ecf8b7c5d6b1318be28110cac284c6721e2f3e66ee182cc",
    "vk_swiftshader_icd.json": "c9eef28b6b984fec220ef0abfecc40b502d46946706e47bfe97707027cb818bd",
}


def restrict():
    s = ctypes.CDLL("libseccomp.so.2")
    s.seccomp_init.argtypes, s.seccomp_init.restype = [ctypes.c_uint32], ctypes.c_void_p
    s.seccomp_syscall_resolve_name.argtypes = [ctypes.c_char_p]
    s.seccomp_rule_add.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_int, ctypes.c_uint]
    s.seccomp_load.argtypes = [ctypes.c_void_p]
    ctx = s.seccomp_init(0x7fff0000)
    if not ctx:
        raise RuntimeError("seccomp init")
    for name in (b"socket", b"io_uring_setup"):
        nr = s.seccomp_syscall_resolve_name(name)
        if nr < 0 or s.seccomp_rule_add(ctx, 0x50000 | errno.EPERM, nr, 0):
            raise RuntimeError("seccomp rule")
    if s.seccomp_load(ctx):
        raise RuntimeError("seccomp load")
    # Fail closed if the process can still create a network socket.
    import socket
    try:
        sock = socket.socket()
    except OSError as e:
        if e.errno != errno.EPERM:
            raise
    else:
        sock.close()
        raise RuntimeError("socket is not blocked")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--chrome", type=Path, required=True, help="existing verified CfT headless shell")
    ap.add_argument("--ephemeral-no-chrome-sandbox", action="store_true",
                    help="only for an already isolated disposable VM without Chrome sandbox support")
    ap.add_argument("--verbose", action="store_true", help="show browser stderr")
    args = ap.parse_args()
    if sys.platform != "linux":
        raise RuntimeError("the optional diagnostic requires Linux libseccomp")
    chrome = args.chrome.resolve(strict=True)
    if chrome.name != "chrome-headless-shell":
        raise ValueError("expected the verified CfT executable")
    for n, digest in EXPECTED.items():
        with (chrome.parent / n).open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError("unknown browser package member: " + n)
    node = shutil.which("node")
    if not node:
        raise RuntimeError("existing Node executable required")
    with tempfile.TemporaryDirectory(prefix="sloprove-wgsl-") as d:
        folder = Path(d)
        home = folder / "home"
        home.mkdir()
        page = folder / "gpu-fixture.html"
        runpy.run_path(str(ROOT / "render.py"))["render_page"](page)
        env = dict(PATH=os.defpath, HOME=str(home), TMPDIR=d, LANG="C.UTF-8",
                   CHROME=str(chrome), PAGE=str(page),
                   CHROME_SHA=EXPECTED[chrome.name], SWIFT_SHA=EXPECTED["libvk_swiftshader.so"],
                   ICD_SHA=EXPECTED["vk_swiftshader_icd.json"])
        if args.ephemeral_no_chrome_sandbox:
            env["EPHEMERAL_NO_CHROME_SANDBOX"] = "1"
        if args.verbose:
            env["VERBOSE"] = "1"
        restrict()
        return subprocess.run([node, str(ROOT / "cdp.mjs")], env=env, cwd=d, timeout=85).returncode


if __name__ == "__main__":
    sys.exit(main())
