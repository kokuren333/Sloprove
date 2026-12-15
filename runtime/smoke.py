"""Build only the local, proof-selected guest. No arbitrary guest input."""
import ast
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile
import sys

os.chdir(Path(__file__).resolve().parents[1])


def run(*args, timeout=60):
    return sp.check_output(args, timeout=timeout, text=True, stdin=sp.DEVNULL)


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


def console_trace(cmd, cases):
    data = "".join(keys for keys, _, _ in cases) + "q"
    trace = sp.check_output(cmd, input=data.encode("ascii"), timeout=12).decode()
    print(trace, end="")
    lines = trace.split("> ")
    check("PASS\n" in lines[0] and lines[-1] == "bye\n", "console did not exit")
    check(len(lines) == len(cases) + 2, "missing or extra command response")
    costs = []
    for line, (keys, result, state) in zip(lines[1:-1], cases):
        active, staged, undo = state
        if result is None:
            vetoes = int(keys in ("v", "V"))
            result = f"{keys} checksum=4320 vetoes={vetoes} low={12*active} commits=32"
        expected = f"{result} active={active} staged={staged} undo={undo}"
        reply, _, retired = line.rstrip("\n").partition(" retired=")
        check(reply == expected and retired.isdecimal() and int(retired) > 0,
              f"after {keys!r} expected {expected!r}, got {line!r}")
        costs.append(int(retired))
    return costs


def test_console(cmd):
    empty, ready = (0, 0, 0), (0, 1, 0)
    enabled, disabled, restored = (1, 1, 1), (0, 1, 1), (1, 1, 0)
    add = "a v1 COUNT_LT 7\n"
    wrong = "a v1 COUNT_LT 6\n"
    controls = [
        ("?", "unknown", empty), ("+", "refused", empty), ("r", "refused", empty),
        (wrong, "refused", empty), ("a v2 COUNT_LT 7\n", "refused", empty),
        ("a v1 COUNT_LE 7\n", "refused", empty), ("a v1 COUNT_LT\n", "refused", empty),
        (add[:-1] + "\0\n", "refused", empty),
        (add[:-1] + "x"*256 + "+hq\n", "refused", empty),
        ("b", None, empty), (add.replace("\n", "\r"), "staged", ready),
        ("+", "monitor on", enabled), ("+", "refused", enabled), ("h", None, enabled),
        ("-", "monitor off", disabled), ("-", "refused", disabled), ("v", None, disabled),
        (wrong, "refused", disabled),
        ("r", "monitor on", restored), ("r", "refused", restored),
        ("-", "monitor off", disabled), ("+", "monitor on", enabled),
        ("r", "monitor off", ready), ("h", None, ready),
    ]
    costs = console_trace(cmd, controls)
    by_case = dict(zip(controls, costs))
    check(by_case["h", None, enabled] < by_case["b", None, empty], "console cost regression")

    # Replay the same work from cold boot, including a failed probe with
    # an undo point, reuse after rejection, and a veto in the alert window.
    totals = []
    for run_key, retry_key in (("h", "v"), ("f", "V")):
        cases = [
            (run_key, None, empty), (add, "staged", ready), (run_key, None, ready),
            ("+", "monitor on", enabled), (run_key, None, enabled),
            ("-", "monitor off", disabled), (run_key, None, disabled),
            ("!", "trial failed", disabled), (run_key, None, disabled),
            ("r", "monitor on", restored), (run_key, None, restored),
            (wrong, "refused", restored), (run_key, None, restored),
            (retry_key, None, restored), (run_key, None, restored),
        ]
        costs = console_trace(cmd, cases)
        overhead = sum(cost for (_, result, _), cost in zip(cases, costs) if result is not None)
        totals.append(sum(costs))
        print(run_key, "lifecycle controls", overhead, "total", totals[-1])
    print("adaptive minus fixed", totals[0] - totals[1])


def queue_result(key, counts, active, monitored):
    """Predict each publication from release times and per-job FIFO order."""
    fixed = {"1": 1, "2": 2, "4": 4, "J": 1, "K": 2, "L": 4}.get(key)
    if fixed is None and not active:
        fixed = 1
    veto = key in "WJKL"
    releases = [[0]*8 + [12]*8, [5]*4 + [12]*8 + [28]*4]
    done = [0, 0]
    waits = [0, 0]
    trace = []
    remaining = switches = dispatches = peak = at_limit = low = 0
    job = 0
    for t in range(32):
        depth = [sum(start <= t for start in times) - n
                 for times, n in zip(releases, done)]
        tag = 0
        if not remaining or not depth[job] or waits[1-job] == 2:
            if t and depth[1-job]:
                job = 1-job
                switches += 1
            tag = remaining = fixed or (4, 1, 2)[min(2, depth[1-job])]
            dispatches += 1
        check(depth[job] > 0, "service before release")
        at_limit += waits[job] == 2
        waits[job] = 0
        if depth[1-job]:
            waits[1-job] += 1
        peak = max(peak, *waits)
        i = done[job]
        batch = chr(ord("Aa"[job]) + i)
        trace.append(f"{tag}{batch}{counts[job][i]}")
        low += monitored and i >= 10
        done[job] += 1
        remaining -= 1
    check(done == [16, 16] and peak <= 2, "invalid scheduling oracle")
    return (f"{key} trace={''.join(trace)} dispatches={dispatches} switches={switches}"
            f" gap={peak} at_limit={at_limit} retries={int(veto)} retried={'P' if veto else '-'}"
            f" low={low} commits=32")


def test_queues(cmd, counts):
    empty, ready = (0, 0, 0), (0, 1, 0)
    enabled, disabled, restored = (1, 1, 1), (0, 1, 1), (1, 1, 0)
    add = "s v1 FAIR 2\n"
    monitor = [("a v1 COUNT_LT 7\n", "staged", ready), ("+", "monitor on", enabled)]

    def work(key, state, monitored=True):
        return key, queue_result(key, counts, state[0], monitored), state

    console_trace(cmd, [
        ("E", "refused", empty), ("R", "refused", empty),
        ("s v2 FAIR 2\n", "refused", empty), ("s v1 FAIR 3\n", "refused", empty),
        ("s v1 FAIR 2\0\n", "refused", empty),
        (add[:-1] + "x"*256 + "Ewq\n", "refused", empty),
        work("w", empty, False), (add[:-1] + "\r", "staged", ready),
        work("w", ready, False), ("E", "scheduler on", enabled),
        ("E", "refused", enabled), work("W", enabled, False),
        *monitor, work("w", enabled), ("D", "scheduler off", disabled),
        ("D", "refused", disabled), work("w", disabled),
        ("T", "trial failed", disabled), work("W", disabled),
        ("s v1 FAIR 1\n", "refused", disabled), ("R", "scheduler on", restored),
        work("w", restored), ("R", "refused", restored),
        ("D", "scheduler off", disabled), ("E", "scheduler on", enabled),
        ("R", "scheduler off", ready), work("w", ready), ("h", None, enabled),
    ])

    # Fixed controls pay for the same monitor but require no scheduler setup.
    totals = {}
    for normal, fault in (("1", "J"), ("2", "K"), ("4", "L"), ("w", "W")):
        setup = monitor.copy()
        state = empty
        if normal == "w":
            setup += [(add, "staged", ready), ("E", "scheduler on", enabled)]
            state = enabled
        costs = console_trace(cmd, setup + [work(k, state) for k in (normal, fault, normal)])
        check(costs[-3] == costs[-1], "queue cost changed on reuse")
        totals[normal] = sum(costs)
        print(normal, "setup", sum(costs[:-3]), "runs", costs[-3:], "total", totals[normal])
    best = min("124", key=totals.get)
    print("best fixed quantum", best, "adaptive minus fixed", totals["w"] - totals[best])


def test(console=False, interactive=False):
    if not Path(".lake/build/lib/lean/AxiomProofs/RecompileRV64.olean").exists():
        run("lake", "build", "AxiomProofs.RecompileRV64", timeout=480)
    policy = os.environ.get("SLOPROVE_POLICY", "COUNT_LT 7")
    check(0 < len(policy) <= 32 and policy.isascii() and policy.startswith("COUNT_LT "), "invalid phrasing")
    report = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "runtime/Emit.lean", policy)
    m = re.fullmatch(r"BLOCKS (\[.+\]) (\[.+\])\s*", report)
    check(m, report)
    blocks = [bytes(ast.literal_eval(group)) for group in m.groups()]
    check(blocks == [bytes.fromhex("930570003325b500"), bytes.fromhex("13257500")], "unexpected plan")
    if console:
        oracle = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "runtime/Schedule.lean")
        counts = [ast.literal_eval(line) for line in oracle.splitlines()]
        check(len(counts) == 2 and all(len(row) == 16 and all(0 <= x <= 8 for x in row)
                                      for row in counts), "invalid window counts")
    with tempfile.TemporaryDirectory(dir="runtime") as tmp:
        base = Path(tmp)
        asm, elf, flat = [base / s for s in ("ops.S", "guest.elf", "image.bin")]
        asm.write_text(".text\n" + "".join(
            f".balign 4\n.globl {name}\n{name}:\n.byte " +
            ",".join(map(str, block)) + "\nret\n"
            for name, block in zip(("original", "compact"), blocks)))
        objs = []
        for src in ("runtime/boot.S", "runtime/kernel.c", asm):
            obj = base / (Path(src).stem + ".o")
            run(os.environ.get("RVCC","clang-21"), "--target=riscv64-unknown-elf",
                "-march=rv64im_zicsr", "-mabi=lp64", "-mcmodel=medany", "-mno-relax",
                *(["-DCONSOLE"] if console else []), "-Os", "-ffreestanding", "-fno-builtin", "-fno-stack-protector",
                "-Wall", "-Wextra", "-Werror", "-c", src, "-o", obj)
            objs.append(obj)
        run("ld.lld", "-m", "elf64lriscv", "--no-relax", "-T", "runtime/image.ld", *objs, "-o", elf)
        run("llvm-objcopy", "-O", "binary", elf, flat)
        image = flat.read_bytes()
        syms = {row.split()[-1]:int(row.split()[0],16)
                for row in run("llvm-nm", elf).splitlines()
                if row.split() and row.split()[-1] in {"bss_start","bss_end","stack_top","image_end"}}
        print("BSS", syms["bss_end"]-syms["bss_start"], "stack reservation",
              syms["stack_top"]-syms["bss_end"], "alignment", syms["bss_start"]-syms["image_end"])
        for b in blocks:
            check(image.count(b + bytes.fromhex("67800000")) == 1, "linked block changed")
        cmd = ["qemu-system-riscv64", "-machine", "virt", "-bios", "none",
               "-accel", "tcg", "-icount", "shift=0,sleep=off", "-smp", "1",
               "-m", "32M", "-nodefaults", "-display", "none", "-monitor", "none",
               "-serial", "stdio", "-nic", "none", "-kernel", elf]
        if interactive:
            sp.run(cmd, check=True)
            return
        if console:
            test_console(cmd)
            test_queues(cmd, counts)
            return
        for _ in range(2):
            trace = run(*cmd, timeout=12)
            print(trace, end="")
            check("checksum=4320" in trace and trace.endswith("PASS\n"), "guest failed")
            base_cost, hot = map(int, re.search(r"base=(\d+) hot=(\d+)", trace).groups())
            check(0 < hot < base_cost, "no net guest instruction gain")
        print("image bytes", len(image))


if __name__ == "__main__":
    if sys.argv[1:] == ["--console"]:
        test(True, True)
    elif not sys.argv[1:]:
        test()
        test(True)
    else:
        raise SystemExit("expected --console or no arguments")
