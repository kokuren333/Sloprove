"""Cold boot the checked COUNT_LT 7 fixture and compare QEMU register traces."""

import hashlib
import json
import re
import struct
import subprocess
import sys

if __package__:
    from . import compare as rv, predicate
else:
    import compare as rv
    import predicate


BASE = 0x80000000
FLASH = 144
STATIC = 48
STACK = 256
MONITOR = 32
MAX_LOG = 512 * 1024
MAX_FRAMES = 192
TIMEOUT = 10
TOP = BASE + FLASH + STATIC + STACK
PAIR, SINGLE = 16, 14  # Word indices in the linked image
IMAGE_SHA256 = "625ee86e91611a9736684c175b9e016c621578693991581c407fdd568979fc3e"
# Attempt zero runs the pair. Only subsequent single calls can roll back.
# Preserve the original final-position names and the five-boot default.
CONTROLS = {"fixed": (-1, 0), "reference": (0, 0), "adaptive": (1, 0)}
DEFAULT_CASES = (*CONTROLS, "veto", "refuse")
FAULTS = {
    (name if index == 7 else f"{name}_{index}"): (index, fail_retry)
    for index in range(1, 8)
    for name, fail_retry in (("veto", False), ("refuse", True))
}
# Signed dispatch mode and one fault bit per attempt, consumed LSB first.
CASES = dict(CONTROLS)
CASES.update({name: (1, (3 if fail_retry else 1) << index)
              for name, (index, fail_retry) in FAULTS.items()})


def link(blocks):
    """Fixed RV64I caller with two fallthrough slots. No assembler input from stdin."""
    pair, single = blocks
    rv.require(blocks == predicate.STORED, "stale blocks")
    rv.decode(pair)
    rv.decode(single)
    words = [
        0x00000417,  #  0 auipc s0,0
        0x1b040113,  #    addi sp,s0,432   one 16-byte frame until shutdown
        0x0b042483,  #    lw s1,176(s0)    dispatch mode
        0x0b442903,  #    lw s2,180(s0)    fault mask
        0x19040413,  #    addi s0,s0,400   cursor ends at sp, s3 starts at reset zero
        0xf0042283,  #  5 lw t0,-256(s0)   fresh input, also on retry
        0x00028513,  #    mv a0,t0
        0x06400593,  #    li a1,100
        0x0004cc63,  #    bltz s1,14       fixed single
        0x00048e63,  #    beqz s1,16       reference or rollback
        0x00012303,  # 10 lw t1,0(sp)      zero denotes empty for this nonzero stream
        0x00530663,  #    beq t1,t0,14     reuse the staged choice, recompute the bit
        0x00512023,  #    sw t0,0(sp)
        0x00030663,  #    beqz t1,16       first trial call uses the pair
        *struct.unpack("<I", single),
        0x00c0006f,  # 15 j 18
        *struct.unpack("<II", pair),
        0x0072a393,  # 18 slti t2,t0,7     pinned caller check
        0x00197e93,  #    andi t4,s2,1
        0x01d54533,  #    xor a0,a0,t4     private fault after fallthrough
        0x00195913,  #    srli s2,s2,1
        0x00750863,  #    beq a0,t2,26
        0x02905063,  #    bge zero,s1,31   stop on reference failure
        0x00000493,  #    li s1,0          disable trial including cache
        0xfb1ff06f,  # 25 j 5              same cursor
        0x00a989b3,  # 26 add s3,s3,a0
        0x00440413,  #    addi s0,s0,4
        0xfa2412e3,  #    bne s0,sp,5
        0x100002b7,  #    lui t0,0x10000   fixture UART
        0x01328023,  # 30 sb s3,0(t0)      sole publication
        0x001002b7,  # 31 lui t0,0x100     virt test finisher
        0x00005337,  #    lui t1,5
        0x55530313,  #    addi t1,t1,0x555
        0x0062a023,  #    sw t1,0(t0)
        0x10500073,  #    wfi              park during shutdown
    ]
    return struct.pack("<36I", *words)


def admission(image, blocks, monitor):
    rv.require(type(monitor) is bool, "monitor flag")
    reserved = STATIC + STACK + (MONITOR if monitor else 0)
    rv.require(type(image) is bytes and len(image) == FLASH and reserved <= predicate.SRAM,
               "flash or SRAM budget")
    for index, block in zip((PAIR, SINGLE), blocks):
        rv.expect(image[index * 4:index * 4 + len(block)], block, "linked block")
    rv.require(hashlib.sha256(image).hexdigest() == IMAGE_SHA256, "changed caller")
    rv.require(predicate.STREAM == (*rv.INPUTS, 2147483647, 2147483647)
               and len(predicate.STREAM) == 8 and all(predicate.STREAM), "stream contract")


def boot(image, case):
    admission(image, predicate.STORED, False)
    rv.require(case in CASES, "unknown boot case")
    mode, faults = CASES[case]
    data = struct.pack("<8i2i", *predicate.STREAM, mode, faults)
    args = ["qemu-system-riscv64", "-machine", "virt", "-smp", "1", "-m", "32M",
            "-accel", "tcg,thread=single,one-insn-per-tb=on", "-bios", "none",
            "-nodefaults", "-no-user-config", "-display", "none", "-nic", "none",
            "-monitor", "none", "-serial", "stdio", "-no-reboot", "-d", "cpu,nochain",
            "-device", f"loader,addr={BASE},cpu-num=0"]
    # No firmware, disk, guest filesystem or temporary executable file.
    for address, payload in ((BASE, image), (BASE + FLASH, data), (TOP - 16, bytes(8))):
        for i, (word,) in enumerate(struct.iter_unpack("<Q", payload)):
            args += ["-device", f"loader,addr={address + 8 * i},data={word},data-len=8"]
    return subprocess.run(args, stdin=subprocess.DEVNULL, capture_output=True,
                          timeout=TIMEOUT, check=True)


def trace(log):
    """Read pre-dispatch PC and all integer registers. No self branches in this image."""
    rv.require(len(log) <= MAX_LOG, "trace size")
    frames = re.split(rb"(?m)^\s*pc\s+", log)[1:]
    rv.require(1 <= len(frames) <= MAX_FRAMES, "trace length")
    rows = []
    for frame in frames:
        pc = int(frame.splitlines()[0], 16) - BASE
        rv.require(0 <= pc < FLASH and pc % 4 == 0, "instruction address")
        regs = re.findall(rb"x(\d+)/(\w+)\s+([0-9a-f]{16})\b", frame)
        rv.require([int(i) for i, _, _ in regs] == list(range(32)), "register frame")
        row = {key.decode(): int(value, 16) for _, key, value in regs}
        rv.require(len(row) == 32 and "sp" in row, "register names")
        row["pc"] = pc // 4
        if rows and row["pc"] == rows[-1]["pc"]:
            rv.require(row == rows[-1] and row["pc"] == 0, "unexpected redispatch")
            continue
        rows.append(row)
    return rows, len(frames) - len(rows)


def charges(rows):
    """Partition successor-confirmed steps by caller word, also charging the retry."""
    pcs = [row["pc"] for row in rows[:-1]]
    groups = dict(startup=range(5), dispatch=(*range(5, 10), 15), reuse=range(10, 14),
                  body=(SINGLE, PAIR, PAIR + 1), check_and_fault=range(18, 23),
                  recovery=range(23, 26), accumulate=range(26, 29),
                  publish=(29, 30), shutdown=range(31, 35))
    costs = {key: sum(pc in words for pc in pcs) for key, words in groups.items()}
    rv.require(sum(costs.values()) == len(pcs), "incomplete instruction accounting")
    return costs


def compare(case, log, uart, blocks):
    """Require every successor, including fallthrough before the private fault."""
    rv.require(case in CASES, "unknown boot case")
    mode, mask = CASES[case]
    fault_index, fail_retry = FAULTS.get(case, (None, False))
    rows, repeats = trace(log)
    pos = 0
    count = 0
    cursor = BASE + 400

    def at(pc, **registers):
        nonlocal pos
        rv.require(pos < len(rows) and rows[pos]["pc"] == pc, "instruction path")
        row = rows[pos]
        # Hold the prefix and input cursor through both faults and shutdown.
        if pc >= 5:
            registers.update(s0=cursor, s1=mode, s2=mask, s3=count)
        for key, value in registers.items():
            rv.require(row.get(key) == value % (1 << 64), f"unexpected {key} at word {pc}")
        pos += 1
        return row

    at(0, s3=0)
    at(1, s0=BASE)
    at(2)
    at(3, s1=mode)
    at(4, s2=mask)
    pair, single = blocks
    hits = body = 0
    attempts = []
    discarded = []
    committed = []
    last = 0
    refused = False
    for index, x in enumerate(predicate.STREAM):
        for retry in (False, True):
            at(5)
            at(6, t0=x)
            at(7, a0=x)
            at(8, a0=x, a1=100)
            if mode >= 0:
                at(9)
            if mode == 1:
                at(10)
                at(11, t1=last)
                if last == x:
                    hits += 1
                else:
                    at(12, t0=x)
                    at(13)
                last = x
            code = pair if mode == 0 or (mode == 1 and index == 0) else single
            _, steps, bit, scratch = rv.completion(code, x, 100)
            if code == pair:
                at(PAIR, a0=x, a1=100)
                at(PAIR + 1, a0=x, a1=7)
            else:
                at(SINGLE, a0=x, a1=100)
                at(SINGLE + 1, a0=bit, a1=scratch)
            done = at(18, a0=bit, a1=scratch, t0=x)
            body += steps
            expected = int(x < 7)
            at(19, t2=expected)
            # Derive the expected flip from the sample and retry, separately
            # from the guest's shifting per-attempt mask.
            flip = int(index == fault_index and (not retry or fail_retry))
            rv.expect(mask & 1, flip, "fault position")
            at(20, t4=flip, a0=bit)
            private = expected ^ flip
            at(21, a0=private)
            mask >>= 1
            check = at(22, a0=private, t2=expected)
            attempts.append([index, steps, done["a0"], done["a1"], check["a0"]])
            if private == bit:
                at(26, a0=expected)
                count = sum(value < 7 for value in predicate.STREAM[:index + 1])
                committed.append(at(27)["s3"])
                cursor += 4
                at(28)
                break
            at(23)
            discarded.append([index, private])
            if retry:
                refused = True
                break
            rv.require(mode == 1 and code == single, "unexpected veto")
            at(24)
            mode = 0
            at(25)
        if refused:
            break

    rv.require(refused == fail_retry and mask == 0, "fault schedule")
    rv.expect(len(committed), fault_index if refused else len(predicate.STREAM), "prefix length")
    if not refused:
        rv.require(count == sum(x < 7 for x in predicate.STREAM) == 3, "alert count")
        at(29)
        at(30, t0=0x10000000)
    rv.expect(uart, b"" if refused else bytes([count]), "publication")
    at(31)
    at(32)
    at(33)
    at(34, t0=0x100000, t1=0x5555)
    final = at(35)  # Successor of shutdown store. WFI itself is outside the count.
    rv.require(pos == len(rows), "trailing dispatch")
    stack = [row["sp"] for row in rows[2:]]
    rv.require(all(sp == TOP - 16 and sp % 16 == 0 for sp in stack), "stack frame")
    costs = charges(rows)
    rv.expect(costs["body"], body, "block execution count")
    return dict(attempts=attempts, hits=hits, discarded=discarded, published=list(uart),
                fault_index=fault_index, fault_mask=CASES[case][1], remaining_mask=final["s2"],
                committed_counts=committed, final_count=final["s3"],
                selected=(pair if mode == 0 else single).hex(), refused=refused,
                costs=costs, body=body, total=len(rows) - 1, entry_repeats=repeats,
                max_sp_depth=TOP - min(stack), peak_ram=None)


def measure(checked, *, live=False, fuel=2, reserve=3, monitor=False, sweep=False):
    rv.require(type(sweep) is bool, "sweep flag")
    host = predicate.replay(checked, live=live, fuel=fuel, reserve=reserve)
    image = link(checked.blocks)
    admission(image, checked.blocks, monitor)
    rv.expect(len(image), host["limits"]["flash_bytes"], "flash limit")
    runs = {}
    for case in (CASES if sweep else DEFAULT_CASES):
        result = boot(image, case)
        run = compare(case, result.stderr, result.stdout, checked.blocks)
        if case in CONTROLS or case == "veto":
            expected = host["loads"]["off"]["runs"][case]
            for key in ("body", "hits", "selected", "published", "discarded"):
                rv.expect(run[key], expected[key], "fixture disagreement")
        runs[case] = run
        run["minus_fixed"] = None if run["refused"] else run["total"] - runs["fixed"]["total"]
    return dict(policy=checked.policy, source=host["source"], stream=host["stream"],
                blocks=host["blocks"], image_sha256=IMAGE_SHA256,
                limits=dict(host["limits"], qemu_seconds=TIMEOUT, trace_bytes=MAX_LOG,
                            trace_frames=MAX_FRAMES, qemu_mib=32),
                layout=dict(flash_bytes=len(image), padding=0, pair_offset=4 * PAIR,
                            single_offset=4 * SINGLE, static_sram=STATIC, stack_reserved=STACK,
                            sram_reserved=STATIC + STACK, with_monitor=STATIC + STACK + MONITOR,
                            monitor_fits=STATIC + STACK + MONITOR <= predicate.SRAM),
                proved_ram_bound=None, runs=runs)


def main():
    try:
        rv.require(sys.argv[1:] in ([], ["--sweep"]),
                   "expected optional --sweep and predicate on stdin")
        checked = predicate.check(sys.stdin.buffer.read(predicate.MAX_BYTES + 1))
        print(json.dumps(measure(checked, sweep=len(sys.argv) == 2), separators=(",", ":")))
    except subprocess.SubprocessError:
        print("boot refused: Lean or QEMU failed or timed out", file=sys.stderr)
        return 2
    except (ValueError, OSError) as exc:
        print(f"boot refused: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
