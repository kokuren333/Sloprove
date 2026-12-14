#!/usr/bin/env python3
"""Unit tests for scripts/gen_move_demo.py (stdlib unittest, no network).

Run: python3 scripts/test_gen_move_demo.py
Covers: both configs (612 + 404 pairs), no-overwrite refusal, --check
pass/fail on tamper, invalid configs, VM list exactness (verified against
Lean `MotionJson.code`), GB ROM header checksums and determinism.
"""

import hashlib
import json
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GEN = ROOT / "scripts" / "gen_move_demo.py"

EXPECTED_VM = {
    (0, 152, 1): [
        "load 0", "pushInt 1", "load 2", "load 1", "sub", "mul", "add",
        "pushInt 0", "lt", "pushInt 0",
        "pushInt 152", "load 0", "pushInt 1", "load 2", "load 1", "sub",
        "mul", "add", "lt", "pushInt 152",
        "load 0", "pushInt 1", "load 2", "load 1", "sub", "mul", "add",
        "select", "select",
    ],
    (0, 100, 2): [
        "load 0", "pushInt 2", "load 2", "load 1", "sub", "mul", "add",
        "pushInt 0", "lt", "pushInt 0",
        "pushInt 100", "load 0", "pushInt 2", "load 2", "load 1", "sub",
        "mul", "add", "lt", "pushInt 100",
        "load 0", "pushInt 2", "load 2", "load 1", "sub", "mul", "add",
        "select", "select",
    ],
}


def run_gen(*argv):
    return subprocess.run(
        [sys.executable, str(GEN), *argv],
        capture_output=True, text=True, cwd=ROOT,
    )


def write_config(tmp: Path, lo: int, hi: int, step: int) -> Path:
    p = tmp / f"cfg-{hi}-{step}.json"
    p.write_bytes(
        ('{"op":"move","min":%d,"max":%d,"step":%d}\n' % (lo, hi, step)).encode()
    )
    return p


def rom_checksums_ok(rom: bytes) -> bool:
    chk = 0
    for i in range(0x134, 0x14D):
        chk = (chk - rom[i] - 1) & 0xFF
    if rom[0x14D] != chk:
        return False
    g = (sum(rom[:0x14E]) + sum(rom[0x150:0x8000])) & 0xFFFF
    return rom[0x14E:0x150] == struct.pack(">H", g)


class TestGenMoveDemo(unittest.TestCase):
    def test_both_configs(self):
        for (lo, hi, step), expect_pairs in (((0, 152, 1), 612), ((0, 100, 2), 404)):
            with self.subTest(config=(lo, hi, step)), tempfile.TemporaryDirectory() as td:
                tmp = Path(td)
                cfg = write_config(tmp, lo, hi, step)
                out = tmp / f"move-{hi}-{step}"
                r = run_gen(str(cfg), str(out))
                self.assertEqual(r.returncode, 0, r.stderr)
                name = f"move-{hi}-{step}"
                check = json.loads((out / f"{name}.check.json").read_text())
                self.assertEqual(check["total_pairs"], expect_pairs)
                self.assertEqual(check["formula_vs_table_mismatches"], 0)
                self.assertTrue(check["traces_ok"])
                self.assertEqual(check["vm_instructions"], 29)
                vm_lines = (out / f"{name}.vm.txt").read_text().splitlines()
                instrs = [ln.split(None, 1)[1] for ln in vm_lines if ln[:3].strip().isdigit()]
                self.assertEqual(instrs, EXPECTED_VM[(lo, hi, step)])
                html = (out / f"{name}.html").read_text()
                self.assertIn(f"Full position x input table ({expect_pairs} pairs)", html)
                # Run the page's own script under Node with a minimal DOM stub:
                # it must print pairs=N formula==table mismatches=0, traces 6/6,
                # and the buttons must drive the position.
                script = html.split("<script>", 1)[1].split("</script>", 1)[0]
                stub = (
                    "var _els={};"
                    "var document={getElementById:function(id){"
                    "if(!_els[id])_els[id]={textContent:'',onclick:null};"
                    "return _els[id];}};\n"
                )
                drive = (
                    "\nfor(var i=0;i<200;i++)_els['btnR'].onclick();"
                    f"if(String(_els['pos'].textContent)!=='{hi}')"
                    "throw new Error('button drive failed: '+_els['pos'].textContent);"
                    "_els['btnL'].onclick();"
                    f"if(String(_els['pos'].textContent)!=='{hi - step}')"
                    "throw new Error('button left failed: '+_els['pos'].textContent);"
                    "console.log('BUTTON-DRIVE pos='+_els['pos'].textContent);"
                    "console.log('RESULT:\\n'+_els['result'].textContent);"
                )
                node = subprocess.run(
                    ["node", "-e", stub + script + drive],
                    capture_output=True, text=True, cwd=ROOT,
                )
                self.assertEqual(node.returncode, 0, node.stderr)
                self.assertIn(f"pairs={expect_pairs} formula==table mismatches=0",
                              node.stdout)
                self.assertIn("traces: 6/6 ok", node.stdout)
                self.assertIn("BUTTON-DRIVE pos=", node.stdout)
                rom = (out / f"{name}.gb").read_bytes()
                self.assertEqual(len(rom), 0x8000)
                self.assertTrue(rom_checksums_ok(rom))
                for fname, meta in check["outputs"].items():
                    data = (out / fname).read_bytes()
                    self.assertEqual(hashlib.sha256(data).hexdigest(), meta["sha256"])
                r2 = run_gen("--check", str(out))
                self.assertEqual(r2.returncode, 0, r2.stdout + r2.stderr)

    def test_no_overwrite_and_deterministic(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            cfg = write_config(tmp, 0, 100, 2)
            out = tmp / "move-100-2"
            self.assertEqual(run_gen(str(cfg), str(out)).returncode, 0)
            before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                      for p in out.iterdir()}
            r = run_gen(str(cfg), str(out))
            self.assertEqual(r.returncode, 2)
            self.assertIn("REFUSED", r.stderr)
            after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                     for p in out.iterdir()}
            self.assertEqual(before, after)  # refused run wrote nothing
            # Deterministic: a second fresh dir gets byte-identical outputs.
            out2 = tmp / "move-100-2-b"
            self.assertEqual(run_gen(str(cfg), str(out2)).returncode, 0)
            for name in before:
                self.assertEqual(
                    hashlib.sha256((out2 / name).read_bytes()).hexdigest(),
                    before[name],
                )

    def test_check_fails_on_tamper(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            cfg = write_config(tmp, 0, 100, 2)
            out = tmp / "move-100-2"
            self.assertEqual(run_gen(str(cfg), str(out)).returncode, 0)
            p = out / "move-100-2.vm.txt"
            p.write_bytes(p.read_bytes() + b"# tampered\n")
            r = run_gen("--check", str(out))
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("MISMATCH", r.stdout)

    def test_invalid_configs_refused(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # max too large for the minimal one-byte GB ROM
            cfg = write_config(tmp, 0, 300, 2)
            out = tmp / "o1"
            self.assertEqual(run_gen(str(cfg), str(out)).returncode, 2)
            self.assertFalse(out.exists())
            # non-canonical spacing
            bad = tmp / "bad.json"
            bad.write_bytes(b'{"op": "move", "min": 0, "max": 100, "step": 2}\n')
            self.assertEqual(run_gen(str(bad), str(tmp / "o2")).returncode, 2)
            # step 0
            cfg0 = write_config(tmp, 0, 100, 0)
            self.assertEqual(run_gen(str(cfg0), str(tmp / "o3")).returncode, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
