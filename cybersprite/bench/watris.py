"""Bound the foreground Node replay and release evidence only on success."""

import os
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
NAMES = ("original", "pilot", "normal", "binaryen")


def fixtures():
    return Path(os.environ.get("SLOPROVE_WASM_FIXTURES") or
                Path.home() / "slop-astra" / "wasm-pilot").absolute()


def main(args):
    if args != ["--fresh-zero"]:
        print("expected --fresh-zero", file=sys.stderr)
        return 2
    directory = fixtures()
    reads = [HERE / "watris-host.mjs", *(directory / (name + ".wasm") for name in NAMES)]
    node = shutil.which("node")
    if node is None:
        print("Node required", file=sys.stderr)
        return 1
    cmd = [node, "--max-old-space-size=64", "--permission",
           *(f"--allow-fs-read={path}" for path in reads),
           "--input-type=module", "-", *args]
    try:
        with (HERE / "watris.mjs").open("rb") as script:
            result = subprocess.run(cmd, cwd=HERE, stdin=script, capture_output=True,
                                    env={"SLOPROVE_WASM_FIXTURES": str(directory)},
                                    timeout=10, check=True)
    except (OSError, subprocess.SubprocessError):
        print("Watris replay refused or exceeded limits", file=sys.stderr)
        return 1
    sys.stdout.buffer.write(result.stdout)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
