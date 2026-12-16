"""Rebuild the reviewed Lean definitions and proofs in a disposable lane directory."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from oracle import LANE, MODULES, ROOT
from wasm_check import digest, require


RESEARCH = {
    "AxiomLang": "7619f23464350409be344bba2c0a490292ddb6517709feaaf8b9bed3b5ec87d4",
    "AxiomProofs": "05bfe5a88e607bf52b99443da924c159b2b965325341ed270aac74643250ea50",
}


def decisions(gate, tables):
    deadline = monotonic() + 120
    with TemporaryDirectory(dir=LANE, prefix="build-zero-") as directory:
        # Compile exactly the bytes checked here, without importing supplied binaries.
        source = Path(directory)
        for package, expected in RESEARCH.items():
            relative = Path(package) / "RecompileWasmZero.lean"
            with (gate / "proofsrc" / relative).open("rb") as stream:
                data = stream.read(8193)
            require(digest(data) == expected, "research source mismatch")
            (source / package).mkdir()
            (source / relative).write_bytes(data)

        def lean(*args, data=b""):
            return subprocess.run(
                ["lean", "-j2", "-DwarningAsError=true", *args], cwd=ROOT,
                env=dict(os.environ, LEAN_PATH=directory), input=data,
                stdout=subprocess.PIPE, check=True,
                timeout=min(60, deadline - monotonic())).stdout.decode().splitlines()

        def build(root, module):
            rel = Path(*module.split("."))
            out = Path(directory) / rel.with_suffix(".olean")
            out.parent.mkdir(exist_ok=True)
            lean("-R", root, "-o", out, root / rel.with_suffix(".lean"))

        # Only use this checkout's dependencies and two pinned local research sources.
        for module in MODULES[:MODULES.index("AxiomLang.RecompileWasm") + 1]:
            build(ROOT / "src", module)
        for package in RESEARCH:
            build(source, package + ".RecompileWasmZero")
        build(LANE, "ZeroRows")
        audit = lean("-R", LANE, LANE / "ZeroProof.lean")
        require(audit == [
            f"'ZeroReplay.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in ("allowed_iff", "accept_sound")
        ], "unexpected proof dependencies")
        return lean("-R", LANE, "--run", LANE / "ZeroRows.lean", data=b"".join(tables))
