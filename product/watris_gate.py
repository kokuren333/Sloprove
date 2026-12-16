"""Rebuild a fixed Lean source closure and check one in-memory Wasm pair."""

import hashlib
import os
from pathlib import Path
import stat
import subprocess
import tempfile
import time

from wasm_size import Refused, layout

HERE = Path(__file__).resolve().parent
REVISION = "a86b4196aee71486a633df3231eefb68f76b4834"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
CONTRACT = REVISION + " fresh-zero active-only no-data-indices"
CHECKER = "a83f641e0baa9aea88b0b685bb0d01080e9d229cdd37f39a2abc82cd664986fa"
# Import order. Never load supplied build products or derive pins from the input directory.
SOURCES = {
    "AxiomLang/Core": "812897b4cdc4fb76e846b4073b855c1d69b56aca92af8ce13de291860ff82b87",
    "AxiomLang/Surface": "a860faf22b92e9ab112efaeb9060b58e163b041cf3b2b02cee7e06fb81972e6a",
    "AxiomVM/VM": "30d33e6bd2618922b07c896c93800f23bda7674365cc6edf11aadd90514071e2",
    "AxiomVM/Encoding": "083ebd7cebe880174c3b645858bbc0259a42d0585ce1e6fc6d1e088bb2f548f4",
    "AxiomLang/RecompilePrefix": "8cb12beb05c52af71e595c7cbc3e33b4c059112061482199dee5aaf54312d724",
    "AxiomLang/RecompileSweep": "be29ccf85efbc77cda151863151e79712e7e85dcd12d690a29436af494e12afc",
    "AxiomLang/RecompileAdmission": "f263799be5e4bc80342bfa8371727ef0f5f069cba6a108d4ab9536c3714120d2",
    "AxiomLang/RecompileWasm": "2bf31ce201a062e73a0bd1f0a291a391f03d52a183684f3f40d828ee3353d0a7",
    "AxiomLang/RecompileWasmZero": "7619f23464350409be344bba2c0a490292ddb6517709feaaf8b9bed3b5ec87d4",
    "AxiomProofs/RecompileWasmZero": "05bfe5a88e607bf52b99443da924c159b2b965325341ed270aac74643250ea50",
}
LIMITS = dict(input_bytes=2987, output_bytes=2708, memory_bytes=65536,
              source_file_bytes=65536, lean_seconds=60)


def proof_root():
    if "SLOPROVE_WASM_PROOFS" in os.environ:
        return Path(os.environ["SLOPROVE_WASM_PROOFS"])
    base = Path(os.environ.get("SLOPROVE_WASM_FIXTURES", Path.home() / "slop-astra/wasm-pilot"))
    return base / "gate/proofsrc"


def pinned(path, digest):
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW), "rb") as file:
        if not stat.S_ISREG(os.fstat(file.fileno()).st_mode):
            raise Refused("lean_source_type")
        data = file.read(LIMITS["source_file_bytes"] + 1)
    if hashlib.sha256(data).hexdigest() != digest:
        raise Refused("lean_source_mismatch")
    return data


def run_lean(pair):
    deadline = time.monotonic() + LIMITS["lean_seconds"]
    with tempfile.TemporaryDirectory(dir=HERE, prefix="watris-") as tmp:
        root = Path(tmp)
        env = dict(PATH=os.environ["PATH"], LEAN_PATH=".")

        def lean(*args, data=b""):
            proc = subprocess.run(["lean", *args], cwd=root, env=env, input=data,
                                  capture_output=True, timeout=deadline - time.monotonic())
            if proc.returncode or proc.stderr:
                raise Refused("lean_rejected" if data else "lean_build_failed")
            return proc.stdout

        # Stage only the bytes that were hashed. No imports from the caller's LEAN_PATH.
        checker = "WatrisGate.lean"
        (root / checker).write_bytes(pinned(HERE / checker, CHECKER))
        sources = proof_root()
        for name, sha in SOURCES.items():
            path = root / (name + ".lean")
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(pinned(sources / (name + ".lean"), sha))
        if lean("--githash").strip() != LEAN_COMMIT.encode():
            raise Refused("lean_version_mismatch")
        flags = ["-DwarningAsError=true", "-R", "."]
        for name in SOURCES:
            lean(*flags, "-o", name + ".olean", name + ".lean")
        return lean(*flags, "--run", checker, CONTRACT, data=pair)


def check_pair(source, candidate, fresh_zero):
    """Only called after validation and the structural pass on these exact bytes."""
    if fresh_zero is not True:
        raise Refused("lean_requires_fresh_zero")
    # propose treats the surrounding bytes as parameters. Establish real section
    # boundaries and memory declarations, independently of the candidate builder.
    for module, size, end in [(source, LIMITS["input_bytes"], 2912),
                              (candidate, LIMITS["output_bytes"], 2633)]:
        if len(module) != size:
            raise Refused("outside_watris_layout")
        pages, imported, data = layout(module)
        if not imported or pages != 1 or data is None or data[:2] != (2391, end):
            raise Refused("outside_watris_layout")
    try:
        return run_lean(source + candidate)
    except subprocess.TimeoutExpired:
        raise Refused("lean_timeout") from None
    except OSError:
        raise Refused("lean_unavailable") from None


def evidence(reply, source, candidate, fresh_zero):
    if not reply:
        raise Refused("lean_evidence_missing")
    if fresh_zero is not True or reply != ("ACCEPT " + CONTRACT + "\n").encode() + source + candidate:
        raise Refused("lean_evidence_mismatch")
    return {
        "accepted": True, "entry": "Recompile.Wasm.Zero.Watris.propose",
        "theorem": "AxiomProofs.Recompile.Wasm.Zero.propose_sound",
        "snapshot_revision": REVISION, "pin_basis": "reviewed_source_sha256",
        "closure_sha256": hashlib.sha256(bytes.fromhex("".join(SOURCES.values()))).hexdigest(),
        "checker_sha256": CHECKER, "lean_version": "4.36.0", "lean_commit": LEAN_COMMIT,
        "fresh_zero": fresh_zero, "no_passive_reads": True, "no_index_uses": True,
        "input_sha256": hashlib.sha256(source).hexdigest(),
        "output_sha256": hashlib.sha256(candidate).hexdigest(),
        "limits": LIMITS,
    }
