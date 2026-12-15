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
    with tempfile.TemporaryDirectory() as tmp:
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
            trace = sp.check_output(cmd, input=b"?b+h-vq", timeout=12).decode()
            print(trace, end="")
            check("unknown" in trace and trace.endswith("bye\n"), "console did not exit")
            rows = re.findall(r"> ([bhv]) retired=(\d+) checksum=4320 vetoes=(\d) low=(\d+)", trace)
            check([(c,v,n) for c,_,v,n in rows] == [("b","0","0"),("h","0","12"),("v","1","0")], "console mismatch")
            check(int(rows[1][1]) < int(rows[0][1]), "console cost regression")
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
