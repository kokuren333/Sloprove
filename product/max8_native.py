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

import max8_trace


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
    return asm_source(ops), ops, depth


def sse2_assembly():
    # xmm0 holds the running maxima. Swap neighbours, then 64-bit halves.
    ops = ["movdqu xmm0,XMMWORD PTR [rdi]", "movdqu xmm1,XMMWORD PTR [rdi+0x10]"]
    for shuffle in (None, 0xb1, 0x4e):
        if shuffle is not None:
            ops.append(f"pshufd xmm1,xmm0,{shuffle:#x}")
        # mask = signed(a > b), result = (a & mask) | (~mask & b).
        ops.extend(["movdqa xmm2,xmm0", "pcmpgtd xmm2,xmm1", "pand xmm0,xmm2",
                    "pandn xmm2,xmm1", "por xmm0,xmm2"])
    ops.extend(["movd eax,xmm0", "ret"])
    return asm_source(ops), ops, 3


def asm_source(ops):
    source = [".intel_syntax noprefix", ".text", ".globl max8", ".type max8,@function",
              "max8:", *ops, ".size max8,.-max8", '.section .note.GNU-stack,"",@progbits']
    return "\n".join(source) + "\n"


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
    chunks = []
    ops = []
    cursor = entry
    for line in listing.splitlines():
        match = re.fullmatch(r"\s*([0-9a-f]+):\s*((?:[0-9a-f]{2} )+)\s+(.+)", line)
        if match:
            if int(match[1], 16) != cursor:
                raise ValueError("disassembly gap")
            chunks.append(bytes.fromhex(match[2]))
            cursor += len(chunks[-1])
            ops.append(" ".join(match[3].split()))
    if not chunks or cursor != entry + size or size > 1024:
        raise ValueError("unexpected function size")
    return chunks, ops


def load_checked(path, code, pointers):
    fn = ctypes.CDLL(str(path.resolve())).max8
    fn.argtypes = [ctypes.POINTER(ctypes.c_int32)] * pointers
    fn.restype = ctypes.c_int32
    if ctypes.string_at(fn, len(code)) != code:
        raise ValueError("loaded text mismatch")
    return fn


def instrumented(compiler, tmp, chunks, ops, tree, windows, expected, limits, sse2):
    if not max8_trace.supported(chunks, ops, limits):
        return max8_trace.skipped(limits, "unsupported instruction shape or size")
    start = perf_counter_ns()
    plan = max8_trace.plan(chunks, ops, tree is not None, sse2)
    source = asm_source(max8_trace.render(plan))
    path = Path(tmp, "trace.so")
    tool([compiler, *FLAGS, "-x", "assembler", "-", "-o", str(path)], tmp, source)
    parts, listing = inspect_code(path, tmp)
    max8_trace.check_copy(plan, parts, listing)
    code = b"".join(parts)
    if len(code) > limits["max_symbol_bytes"]:
        raise ValueError("instrumented symbol too large")
    fn = load_checked(path, code, 2)
    trace = max8_trace.replay(fn, chunks, ops, tree, windows, expected, limits, sse2)
    trace["metrics"].update(instrumented_code_bytes=len(code),
                            trace_build_replay_wall_ns=perf_counter_ns() - start)
    return trace


def native(variant, tree, windows, expected, timed, trace_limits=None, kernels=None):
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise ValueError("requires Linux x86-64")
    compiler = variant if tree is None else ("gcc" if shutil.which("gcc") else "clang")
    if not shutil.which(compiler):
        if tree is None:
            row = dict(status="skipped", correct=None, metrics={}, reason="missing compiler")
            if trace_limits:
                row["trace"] = max8_trace.skipped(trace_limits, row["reason"])
            return row
        raise ValueError("requires gcc or clang")
    with tempfile.TemporaryDirectory(dir="product", prefix="max8-") as tmp:
        path = Path(tmp, "kernel.so")
        version = tool([compiler, "-dumpfullversion", "-dumpversion"], tmp).strip()
        binutils = tool(["objdump", "--version"], tmp).splitlines()[0].split()[-1]
        start = perf_counter_ns()
        if tree is None:
            source, language = BASELINE, "c"
        else:
            source, intended, depth = sse2_assembly() if variant == "sse2" else assembly(tree)
            language = "assembler"
        tool([compiler, *FLAGS, "-x", language, "-", "-o", str(path)], tmp, source)
        elapsed = perf_counter_ns() - start
        chunks, ops = inspect_code(path, tmp)
        code = b"".join(chunks)
        if tree is not None and ops != intended:
            raise ValueError("unexpected lowering")
        fn = load_checked(path, code, 1)
        results = [fn((ctypes.c_int32 * 8)(*xs)) for xs in windows]
        if results != expected:
            raise ValueError("native replay mismatch")
        if trace_limits:
            trace = instrumented(compiler, tmp, chunks, ops, tree, windows, expected, trace_limits,
                                 variant == "sse2")

    metrics = dict(code_bytes=len(code), derived_instructions=None)
    if ops[-1] == "ret" and all(op.split()[0] in STRAIGHT for op in ops[:-1]):
        metrics["derived_instructions"] = len(ops) * len(windows)
    if timed:
        metrics["compile_link_wall_ns"] = elapsed
    if tree is not None:
        metrics.update(comparisons=7, comparison_depth=depth)
    if variant == "sse2":
        metrics.update(vector_comparisons=3, lane_comparisons=12)
    row = dict(status="fixture", correct=True, metrics=metrics, results=results,
               compiler=compiler, version=version, objdump=binutils, flags=FLAGS,
               language=language, source=source, instructions=ops, code_hex=code.hex())
    if trace_limits:
        if (trace["status"] == "measured" and metrics["derived_instructions"] is not None
                and trace["metrics"]["observed_instructions"] != metrics["derived_instructions"]):
            raise ValueError("trace disagrees with disassembly")
        row["trace"] = trace
    if kernels is not None:
        # Keep this exact checked mapping alive after removing its temporary file.
        kernels[variant] = fn
    return row
