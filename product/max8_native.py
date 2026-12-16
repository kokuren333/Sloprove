"""Fixed x86-64 SysV lowering and local comparison. Never accept source from stdin."""

import ctypes
import os
import platform
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from time import perf_counter_ns


FLAGS = ["-pipe", "-march=x86-64", "-mtune=generic", "-O3", "-fcf-protection=none",
         "-fPIC", "-shared", "-nostdlib"]
BASELINE = """int max8(const int *x) {
    int best = x[0];
    for (int i = 1; i < 8; ++i)
        if (x[i] > best) best = x[i];
    return best;
}
"""
STRAIGHT = set("mov cmp cmovl cmovg movd movdqa movdqu pshufd pcmpgtd pand pandn por psrldq".split())


def assembly(tree):
    # Evaluate left first, keeping its result live during the right subtree.
    # All four registers are caller-saved. RDI remains the window base.
    regs = ("eax", "ecx", "edx", "esi")
    ops = []

    def visit(t, level):
        dst = regs[level]
        if type(t) is int:
            offset = f"+{4 * t:#x}" if t else ""
            ops.append(f"mov {dst},DWORD PTR [rdi{offset}]")
            return 0
        left = visit(t[0], level)
        right = visit(t[1], level + 1)
        src = regs[level + 1]
        ops.extend([f"cmp {dst},{src}", f"cmovl {dst},{src}"])
        return 1 + max(left, right)

    depth = visit(tree, 0)
    ops.append("ret")
    source = [".intel_syntax noprefix", ".text", ".globl max8", ".type max8,@function",
              "max8:", *ops, ".size max8,.-max8", '.section .note.GNU-stack,"",@progbits']
    return "\n".join(source) + "\n", ops, depth


def tool(args, tmp, source=None):
    proc = subprocess.run(args, input=source, text=True, capture_output=True, timeout=30,
                          check=True, env=dict(os.environ, TMPDIR=tmp, LC_ALL="C"))
    return proc.stdout


def inspect_code(path, tmp):
    listing = tool(["objdump", "-t", "-d", "-Mintel", "--disassemble=max8", "--insn-width=16",
                    str(path)], tmp)
    symbols = [line.split() for line in listing.splitlines() if line.endswith(" max8")]
    if len(symbols) != 1 or symbols[0][1:-2] != ["g", "F", ".text"]:
        raise ValueError("expected one max8 function")
    entry, size = int(symbols[0][0], 16), int(symbols[0][-2], 16)
    code = bytearray()
    ops = []
    for line in listing.splitlines():
        match = re.fullmatch(r"\s*([0-9a-f]+):\s*((?:[0-9a-f]{2} )+)\s+(.+)", line)
        if match:
            if int(match[1], 16) != entry + len(code):
                raise ValueError("disassembly gap")
            code.extend(bytes.fromhex(match[2]))
            ops.append(" ".join(match[3].split()))
    if not code or len(code) != size or size > 1024:
        raise ValueError("unexpected function size")
    return bytes(code), ops


def native(variant, tree, windows, expected, timed):
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise ValueError("requires Linux x86-64")
    compiler = variant if tree is None else ("gcc" if shutil.which("gcc") else "clang")
    if not shutil.which(compiler):
        if tree is None:
            return dict(status="skipped", correct=None, metrics={}, reason="missing compiler")
        raise ValueError("requires gcc or clang")
    with tempfile.TemporaryDirectory(dir="product", prefix="max8-") as tmp:
        path = Path(tmp, "kernel.so")
        version = tool([compiler, "-dumpfullversion", "-dumpversion"], tmp).strip()
        binutils = tool(["objdump", "--version"], tmp).splitlines()[0].split()[-1]
        start = perf_counter_ns()
        if tree is None:
            source, language = BASELINE, "c"
        else:
            source, intended, depth = assembly(tree)
            language = "assembler"
        tool([compiler, *FLAGS, "-x", language, "-", "-o", str(path)], tmp, source)
        elapsed = perf_counter_ns() - start
        code, ops = inspect_code(path, tmp)
        if tree is not None and ops != intended:
            raise ValueError("unexpected lowering")
        fn = ctypes.CDLL(str(path.resolve())).max8
        fn.argtypes = [ctypes.POINTER(ctypes.c_int32)]
        fn.restype = ctypes.c_int32
        if ctypes.string_at(fn, len(code)) != code:
            raise ValueError("loaded text mismatch")
        results = [fn((ctypes.c_int32 * 8)(*xs)) for xs in windows]
        if results != expected:
            raise ValueError("native replay mismatch")

    metrics = dict(code_bytes=len(code), derived_instructions=None)
    if ops[-1] == "ret" and all(op.split()[0] in STRAIGHT for op in ops[:-1]):
        metrics["derived_instructions"] = len(ops) * len(windows)
    if timed:
        metrics["compile_link_wall_ns"] = elapsed
    if tree is not None:
        metrics.update(comparisons=7, comparison_depth=depth)
    return dict(status="fixture", correct=True, metrics=metrics, results=results,
                compiler=compiler, version=version, objdump=binutils, flags=FLAGS,
                language=language, source=source, instructions=ops, code_hex=code.hex())
