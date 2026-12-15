"""Build local imports and pass the task and optional stdin to Lean."""

import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from optimize import COMMON, LEAN, imports

RV64 = ("AxiomLang/RecompileMask", "AxiomLang/RecompileRV64")
CLI = [*LEAN, "--run", "product/os/Plan.lean"]

if __name__ == "__main__":
    with imports(COMMON + RV64) as env:
        sys.exit(subprocess.run([*CLI, *sys.argv[1:]], env=env).returncode)
