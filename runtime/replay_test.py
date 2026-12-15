"""Observe one real launcher invocation in a disposable test process."""
import hashlib
import os
from pathlib import Path
import runpy
import sys


def observe_launcher():
    policy = os.environ.get("SLOPROVE_POLICY", "COUNT_LT 7")
    launches = []

    def observe(event, args):
        if event != "subprocess.Popen":
            return
        tool, argv, _, env = args
        child_env = os.environ if env is None else env
        if "SLOPROVE_POLICY" in child_env or (env is not None and b"SLOPROVE_POLICY" in env):
            raise RuntimeError("proposal variable inherited")
        if tool == "lake" and "runtime/Emit.lean" in argv:
            if argv != ["lake", "env", "lean", "-DwarningAsError=true", "--run",
                        "runtime/Emit.lean", policy]:
                raise RuntimeError("expected one intact proposal argument")
            launches.append("emit")
            return
        if any(policy in str(arg) for arg in argv):
            raise RuntimeError("proposal forwarded outside emission")
        launches.append(tool)
        if tool == "qemu-system-riscv64":
            expected = ("-machine virt -bios none -accel tcg -icount shift=0,sleep=off "
                        "-smp 1 -m 32M -nodefaults -display none -monitor none "
                        "-serial stdio -nic none -kernel").split()
            if argv[1:-1] != expected:
                raise RuntimeError("unexpected replay machine or UART routing")
            # Compare the complete boot input while the temporary ELF exists.
            print("test ELF sha256", hashlib.sha256(Path(argv[-1]).read_bytes()).hexdigest(),
                  flush=True)

    # Observe direct calls only. This hook neither substitutes tools nor
    # authenticates the file after observation.
    sys.addaudithook(observe)
    try:
        runpy.run_path("runtime/smoke.py", run_name="__main__")
    except SystemExit:
        if launches != ["emit"]:
            raise RuntimeError("expected refusal at emission alone") from None
        print("test stopped after emission", file=sys.stderr)
        raise
    if launches.count("emit") != 1 or launches.count("qemu-system-riscv64") != 1:
        raise RuntimeError("expected one emission and one boot")


if __name__ == "__main__":
    if sys.argv[1:] not in (["--replay"], ["--console"]):
        raise SystemExit("expected --replay or --console")
    observe_launcher()
