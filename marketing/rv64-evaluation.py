"""Foreground, fixed-input Lean and QEMU release probe. Run from repository root."""
import json
import os
import struct
import subprocess
from time import monotonic_ns

INPUTS = (7, -(1 << 31), -1, 6, 8, (1 << 31) - 1)
BASE = 0x80000000
DATA = BASE + 4096
QEMU = ("qemu-system-riscv64 -machine virt -accel tcg,thread=single -icount shift=0,sleep=off "
        "-smp 1 -m 32M -bios none -nodefaults -no-user-config -display none "
        "-monitor none -serial stdio -nic none -no-reboot").split()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def kernel():
    run = subprocess.run(
        ["lean", "-DwarningAsError=true", "--run", "marketing/RV64Evaluation.lean"],
        env=dict(os.environ, LEAN_PATH=".lake/build/lib/lean"),
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, timeout=30, check=True)
    pair, single, fuel, labels, results = json.loads(run.stdout)
    require(labels == [False, False, True, False, False, False], "decision key")
    require(results == [int(x < 7) for x in INPUTS], "VM oracle")
    # Independent RV64I fields. Never forward a proposal or arbitrary Lean output.
    src = struct.unpack("<II", bytes(pair))
    dst, = struct.unpack("<I", bytes(single))
    require(src == ((7 << 20) | (11 << 7) | 0x13,
                    (11 << 20) | (10 << 15) | (2 << 12) | (10 << 7) | 0x33), "pair")
    require(dst == (7 << 20) | (10 << 15) | (2 << 12) | (10 << 7) | 0x13
            and fuel == 1, "single")
    return src, dst


def addi(rd, rs, imm):
    require(-2048 <= imm < 2048, "immediate")
    return (imm & 4095) << 20 | rs << 15 | rd << 7 | 0x13


def jump(rd, offset):
    require(-2048 <= offset < 2048 and offset % 4 == 0, "local JAL")
    return ((offset & 0x100000) << 11 | (offset & 0x7fe) << 20 |
            (offset & 0x800) << 9 | (offset & 0xff000) | rd << 7 | 0x6f)


def bne(rs, other, offset):
    require(-4096 <= offset < 4096 and offset % 4 == 0, "local BNE")
    return ((offset & 0x1000) << 19 | (offset & 0x7e0) << 20 | other << 20 |
            rs << 15 | 1 << 12 | (offset & 30) << 7 | (offset & 0x800) >> 4 | 0x63)


def image(src, dst, mode, n):
    # x15 = image base, x16 = one volatile entry, x8 = next private record.
    # Each record starts as a signed i32 and ends as two diagnostic u64s.
    require(1 <= n <= 48 and mode in ("reference", "zero", "fault"), "fixture bounds")
    adaptive = mode != "reference"
    pair, single = 8, 20
    ret = 0x00008067
    code = [0x797, jump(0, 24 if adaptive else 16), *src, ret]  # auipc x15,0
    if adaptive:
        code.extend([dst, ret])
    emit = code.append
    emit(0x1437)  # lui x8,1
    emit(0x00f40433)  # add x8,x8,x15
    emit(0xb0202973)  # csrr x18,minstret

    def call(indirect):
        emit(0x00042503)  # lw a0,0(x8), sign-extended
        emit(addi(11, 0, 100))
        emit(0x000800e7 if indirect else jump(1, pair - 4 * len(code)))

    def commit():
        emit(0x00a43023)  # sd a0,0(x8)
        emit(0x00b43423)  # sd a1,8(x8), for diagnostics only
        emit(addi(8, 8, 16))

    def batch(count, indirect, profile=False):
        emit(addi(9, 8, count * 16))
        start = len(code)
        call(indirect)
        commit()
        if profile:
            emit(addi(7, 7, 1))
        emit(bne(8, 9, 4 * (start - len(code))))

    if adaptive:
        emit(addi(7, 0, 0))
    batch(6, False, adaptive)
    if adaptive:
        # A miss leaves the slot pointing at the pair. Check the installed
        # SLTI against a separate literal before the next fresh call.
        emit(addi(16, 15, pair))
        emit(addi(6, 0, 6))
        emit(bne(7, 6, 24))
        emit(0x0147a283)  # lw x5,20(x15)
        emit(0x00752337)  # lui x6,0x752
        emit(addi(6, 6, 0x513))
        emit(bne(5, 6, 8))
        emit(addi(16, 15, single))

        # First fresh x=7 is a canary. A wrong tentative value invalidates
        # the slot. Reload the original input before committing either path.
        call(True)
        if mode == "fault":
            emit(addi(10, 10, 1))
        emit(bne(10, 0, 8))
        emit(jump(0, 20))
        emit(addi(16, 15, pair))
        call(True)
        commit()
        if n > 1:
            batch(n - 1, True)
    else:
        batch(n, False)
    emit(0xb02029f3)  # csrr x19,minstret
    batch(n, adaptive)  # warm reuse, including a cleared slot after veto
    emit(0xb0202a73)  # csrr x20,minstret
    for off, reg in enumerate([18, 19, 20, 8]):
        emit(reg << 20 | 8 << 15 | 3 << 12 | (8 * off) << 7 | 0x23)  # sd
    # Dump records and counts only after measurement, then terminate virt.
    emit(addi(9, 8, 32))
    emit(0x1437)
    emit(0x00f40433)
    emit(0x100002b7)  # UART
    emit(0x00044303)  # lbu x6,0(x8)
    emit(0x00628023)  # sb x6,0(x5)
    emit(addi(8, 8, 1))
    emit(bne(8, 9, -12))
    code.extend([0x001002b7, 0x00005337, 0x55530313, 0x0062a023])
    return code


def replay(blocks, mode, n):
    code = image(*blocks, mode, n)
    inputs = INPUTS + tuple(INPUTS[i % 6] for i in range(n)) * 2
    require(len(code) * 4 <= 4096 and len(inputs) * 16 + 32 <= 4096, "RAM")
    args = QEMU.copy()
    for base, stride, words in [(BASE, 4, code), (DATA, 16, inputs)]:
        for i, w in enumerate(words):
            args.extend(["-device", f"loader,addr={base + stride*i:#x},data={w & 0xffffffff:#x},data-len=4"])
    try:
        result = subprocess.run(args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                check=True, timeout=5).stdout
    except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as exc:
        raise RuntimeError(f"QEMU {mode} n={n} {type(exc).__name__}") from None
    require(len(result) == 16 * len(inputs) + 32, "UART length")
    for i, x in enumerate(inputs):
        a0, a1 = struct.unpack_from("<QQ", result, i * 16)
        scratch = 100 if mode == "zero" and i >= 6 else 7
        require((a0, a1) == (int(x < 7), scratch), f"{mode} n={n} row={i}")
    start, middle, end, cursor = struct.unpack_from("<QQQQ", result, -32)
    require(cursor == DATA + len(inputs) * 16, "commit cursor")
    # One counter read and one end pointer per loop, ten instructions
    # per pair iteration (nine for single). Cold also profiles six calls.
    cold, warm = 63 + 10 * n, 2 + 10 * n
    if mode != "reference":
        # Initialize and increment the hot count, check and select, then
        # check the canary. At n=1 the remaining loop needs no end pointer.
        cold += 7 + 8 + 1 - int(n == 1)
        if mode == "zero":
            cold -= n
            warm -= n
        else:
            cold += 6  # injection, reset and retry, net of skipped jump and shorter trial
    require((middle - start, end - middle) == (cold, warm), f"{mode} n={n} counter mismatch")
    return middle - start, end - middle, len(code) * 4


def main():
    start = monotonic_ns()
    blocks = kernel()
    print("leanAndCheckUs", (monotonic_ns() - start) // 1000)
    print("mode n cold warm codeBytes replayUs")
    for n in (1, 6, 12, 16, 17, 24, 48):
        for mode in ("reference", "zero", "fault"):
            start = monotonic_ns()
            row = replay(blocks, mode, n)
            print(mode, n, *row, (monotonic_ns() - start) // 1000)


if __name__ == "__main__":
    main()
