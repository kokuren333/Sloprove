"""Run the Lean CLI from the repository root with disposable local imports."""

import os
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from pathlib import Path


# Import closure of AxiomLang.RecompileWasmWide, in dependency order.
MODULES = (
    "AxiomLang/Core", "AxiomLang/Surface", "AxiomVM/VM", "AxiomVM/Encoding",
    "AxiomLang/RecompilePrefix", "AxiomLang/RecompileSweep",
    "AxiomLang/RecompileAdmission", "AxiomLang/RecompileWasm",
    "AxiomLang/RecompileWasmWide",
)
LEAN = ["lean", "-DwarningAsError=true"]
CLI = [*LEAN, "--run", "product/Optimizer.lean"]


@contextmanager
def imports():
    with tempfile.TemporaryDirectory(dir="product", prefix="build-") as tmp:
        env = dict(os.environ, LEAN_PATH=str(Path(tmp).resolve()))
        for module in MODULES:
            target = Path(tmp, module + ".olean")
            target.parent.mkdir(exist_ok=True)
            build = subprocess.run([*LEAN, "-R", "src", "-o", target, f"src/{module}.lean"],
                                   env=env, stdout=subprocess.PIPE)
            if build.returncode:
                sys.stderr.buffer.write(build.stdout)
                build.check_returncode()
        yield env


if __name__ == "__main__":
    with imports() as env:
        sys.exit(subprocess.run([*CLI, *sys.argv[1:]], env=env).returncode)
