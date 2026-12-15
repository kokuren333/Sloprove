"""Suite-only observation of the linked RV64IM guest's shared stack."""
import os
import re
import select
import struct
import subprocess as sp
import time


def sites(text, base):
    # The unrelaxed boot.S starts with AUIPC sp then ADDI sp,sp.
    words = [w for w, in struct.iter_unpack("<I", text)]
    if len(words) < 2 or words[0] & 0xfff != 0x117 or words[1] & 0xfffff != 0x10113:
        raise RuntimeError("unexpected stack initialization")
    changes, stops = {}, set()
    for i, word in enumerate(words[2:], 2):
        pc = base + 4*i
        opcode = word & 127
        if opcode in (0x23, 0x63):  # Stores and branches have no rd.
            continue
        if opcode not in (0x03, 0x13, 0x17, 0x1b, 0x33, 0x37, 0x3b, 0x67, 0x6f, 0x73):
            raise RuntimeError(f"unsupported instruction class at {pc:#x}")
        if ((word >> 7) & 31) == 2:
            if word & 0xfffff != 0x10113:  # ADDI sp,sp,imm12
                raise RuntimeError(f"unexpected stack write at {pc:#x}")
            changes[pc] = (word >> 20) - ((word >> 31) << 12)
        # finish() ends in a word store followed by a self jump.
        if word == 0x6f and words[i-1] & 0x707f == 0x2023:
            stops.add(pc-4)
    if not changes or not stops:
        raise RuntimeError("missing stack or exit sites")
    return changes, stops


def frames(lines):
    pc = pointer = None
    for line in lines:
        if line.startswith(b" pc "):
            if pc is not None:
                raise RuntimeError("incomplete register frame")
            pc = int(line.split()[1], 16)
        elif b"x2/sp" in line:
            match = re.search(rb"\bx2/sp +([0-9a-f]{16})\b", line)
            if not match or pc is None or pointer is not None:
                raise RuntimeError("invalid stack register")
            pointer = int(match[1], 16)
        elif line.startswith(b" x28/"):
            if pc is None or pointer is None or b"x31/t6" not in line:
                raise RuntimeError("missing stack observation")
            yield pc, pointer
            pc = pointer = None
    if pc is not None:
        raise RuntimeError("truncated register frame")


def minimum(samples, start, changes, stops, bottom, top):
    expected_pc, expected_sp = start, top
    lowest = top
    previous = None
    count = repeats = 0
    for pc, pointer in samples:
        if pointer % 16 or not bottom <= pointer <= top:
            raise RuntimeError(f"unaligned or out of bounds sp={pointer:#x} at {pc:#x}")
        if previous == (pc, pointer):
            # A translation block can be entered again before retirement.
            repeats += 1
            continue
        if (expected_pc is not None and pc != expected_pc) or pointer != expected_sp:
            raise RuntimeError(f"missing or inconsistent stack transition at {pc:#x}")
        if previous is not None and (previous[0] in stops or pc == start):
            raise RuntimeError("unexpected trace boundary")
        previous = pc, pointer
        lowest = min(lowest, pointer)
        expected_pc = None
        if pc in changes:
            expected_pc = pc + 4
            expected_sp += changes[pc]
            count += 1
    if previous is None or previous[0] not in stops or expected_pc is not None or lowest == top:
        raise RuntimeError("incomplete stack trace")
    return lowest, count, repeats


def cpu_lines(proc, deadline, expected):
    # Drain both pipes and retain only a partial line between chunks.
    pipes = [proc.stdout, proc.stderr]
    pending = b""
    remaining = 4 * 1024 * 1024
    while pipes:
        left = deadline - time.monotonic()
        if left <= 0:
            raise RuntimeError("stack replay timed out")
        for pipe in select.select(pipes, [], [], left)[0]:
            data = os.read(pipe.fileno(), 65536)
            if not data:
                pipes.remove(pipe)
            elif pipe is proc.stdout:
                if not expected.startswith(data):
                    raise RuntimeError("stack replay changed serial output")
                expected = expected[len(data):]
            else:
                remaining -= len(data)
                lines = (pending + data).split(b"\n")
                pending = lines.pop()
                if remaining < 0 or len(pending) > 1024:
                    raise RuntimeError("stack trace limit exceeded")
                yield from lines
    if pending or expected:
        raise RuntimeError("truncated stack replay")


def observe(cmd, syms, text, keys, output, status=0):
    base, bottom, top = (syms[k] for k in ("_start", "bss_end", "stack_top"))
    if top % 16 or top-bottom != 4096 or top-base > 16384:
        raise RuntimeError("unexpected linked stack reservation")
    changes, stops = sites(text, base)
    start = base + 8
    targets = {start, *changes, *stops, *(pc+4 for pc in changes)}
    trace = list(cmd)
    trace[trace.index("tcg")] = "tcg,one-insn-per-tb=on"
    trace += ["-d", "cpu,nochain", "-dfilter", ",".join(f"{pc:#x}+4" for pc in sorted(targets))]
    if len(keys) > 128 or len(output) > 8192:
        raise RuntimeError("stack replay exceeds serial limits")
    deadline = time.monotonic() + 12
    with sp.Popen(trace, stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.PIPE) as proc:
        try:
            proc.stdin.write(keys.encode("ascii"))
            proc.stdin.close()
            lines = cpu_lines(proc, deadline, output.encode("ascii"))
            low, count, repeats = minimum(frames(lines), start, changes, stops, bottom, top)
            if proc.wait(timeout=deadline-time.monotonic()) != status:
                raise RuntimeError("stack replay changed exit status")
        finally:
            if proc.poll() is None:
                proc.kill()
    print("stack", keys.splitlines()[-1] if keys else "small", "exit", status,
          "min_sp", hex(low), "depth", top-low, "remaining", low-bottom,
          "reserved", top-base, "adjustments", count, "repeats", repeats)


def test_observer():
    def measure(samples, delta=-16):
        return minimum(samples, 8, {12: -16, 20: delta}, {28}, 32, 64)

    valid = [(8, 64), (12, 64), (16, 48), (20, 48), (24, 32), (28, 32)]
    if measure(valid[:2] + valid[1:]) != (32, 2, 1):
        raise RuntimeError("incorrect stack depth or duplicate handling")
    missing = frames([b" pc 0000000000000008", b" x28/t3 ... x31/t6"])
    bad = [(samples, -16) for samples in ([], valid[1:], valid[:-1], valid[:2]+valid[3:], missing)]
    bad.append((valid, 16))  # Valid pointers, wrong successor delta.
    # Match the delta so only the independent alignment or range check can fail.
    for pointer in (33, 16, 80):
        bad.append((valid[:4] + [(24, pointer), (28, pointer)], pointer-48))
    for samples, delta in bad:
        try:
            measure(samples, delta)
        except RuntimeError:
            continue
        raise RuntimeError("accepted invalid stack trace")
    print("refused", len(bad), "invalid stack traces")
