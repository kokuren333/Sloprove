"""Compile the small pinned import closure offline in a fresh lane-local directory."""
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

LANE = Path(__file__).resolve().parent
ROOT = LANE.parent
MODULES = (
    "AxiomLang.Core", "AxiomLang.Surface", "AxiomVM.VM", "AxiomVM.Encoding",
    "AxiomLang.RecompilePrefix", "AxiomLang.RecompileSweep",
    "AxiomLang.RecompileAdmission", "AxiomLang.RecompileWasm",
    "AxiomLang.RecompileMask", "AxiomLang.RecompileRV64",
    "AxiomProofs.RecompileMask", "AxiomProofs.RecompileRV64", "runtime.Emit",
)
ORIGINAL = tuple((live, fuel) for live in (False, True) for fuel in (0, 2, 4, 8))
HELD_OUT = tuple((live, fuel) for live in (False, True) for fuel in (5, 9, 12, 17)) + ((True, 1),)
STREAM = (-2147483648, -1, 0, 6, 7, 8, 2147483647)


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


@contextmanager
def lean_fixture():
    deadline = monotonic() + 120
    with TemporaryDirectory(dir=LANE, prefix="build-") as tmp:
        def lean(*args, data=""):
            proc = subprocess.run(
                ["lean", "-j2", "-DwarningAsError=true", *args], cwd=ROOT,
                env=dict(os.environ, LEAN_PATH=tmp), input=data,
                stdout=subprocess.PIPE, text=True, timeout=min(60, deadline - monotonic()))
            if proc.returncode:
                raise RuntimeError("Lean fixture failed\n" + proc.stdout)
            return proc.stdout.splitlines()

        for mod in MODULES:
            base = {"AxiomProofs": "proofs", "runtime": "."}.get(mod.split(".")[0], "src")
            rel = Path(*mod.split("."))
            out = Path(tmp) / rel.with_suffix(".olean")
            out.parent.mkdir(exist_ok=True)
            lean("-R", base, "-o", out, Path(base) / rel.with_suffix(".lean"))
        lean("-R", LANE, "-o", Path(tmp) / "PredicateCore.olean", LANE / "PredicateCore.lean")
        yield lean


def oracle(lean):
    lines = lean(LANE / "Oracle.lean")
    cases = ORIGINAL + HELD_OUT
    check(len(lines) == len(cases) + len(STREAM), "incomplete Lean fixture")
    decisions = {}
    for (live, fuel), line in zip(cases, lines):
        key, budget, verdict = line.split()
        check((key, budget) == (str(live).lower(), str(fuel)), "unexpected Lean case")
        check(verdict in ("keep", "replace", "refuse"), "unknown Lean outcome")
        decisions[live, fuel] = verdict
    blocks = {"reference": [], "compact": []}
    for x, line in zip(STREAM, lines[len(cases):]):
        tag, value, pair, single = line.split()
        check((tag, value) == ("sample", str(x)), "unexpected Lean sample")
        check(pair == single == str(int(x < 7)), "wrong signed comparison")
        blocks["reference"].append(int(pair))
        blocks["compact"].append(int(single))
    return decisions, blocks
