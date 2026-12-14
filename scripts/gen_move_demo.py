#!/usr/bin/env python3
"""One-command minimal generator for the Sloprove move demo (thread t/34).

From ONE canonical JSON config, e.g. {"op":"move","min":0,"max":100,"step":2},
produce THREE outputs in a fresh directory, without overwriting anything:

  1. <name>.vm.txt   -- the compiled AxiomVM instruction list for the move
                        rule (MotionJson.code in tests/MotionJson.lean, PR #57).
                        29 instructions, budget (29, 8); the exact list was
                        verified against Lean (`lake env lean` #eval, see
                        demo/README.md).
  2. <name>.html     -- a single self-contained HTML page implementing the
                        same rule: interactive left/right/both buttons, the
                        full position x input table, and the reachable-start
                        reversal traces. The page re-checks formula vs button
                        table for every pair on load.
  3. <name>.gb       -- a minimal self-made Game Boy ROM (hand-assembled
                        SM83) implementing the same rule: one update per
                        VBlank, joypad bits read from P1, x in WRAM 0xC000,
                        update counter at 0xC001, raw pressed bits at 0xC002
                        (both-pressed = 3 is distinguishable from no input = 0).

Plus <name>.check.json: machine-readable check log (pair counts, the
reachable-start trace replay, sha256 of each output, boundary notes).

Rules (from PR #57 review checklist and t/34 seq 9):
  - NEVER overwrite an existing output. If any target file exists, exit 2
    and write nothing. Collision behaviour is exercised by
    scripts/test_gen_move_demo.py in a disposable directory.
  - `--check OUT_DIR` re-derives every output in memory and compares it
    byte-for-byte with the files on disk; exit 0 only if all match.
  - The minimal GB ROM supports min=0, max<=255, step<=255, max+step<=255
    (one byte of WRAM holds x; the inc compare needs max+1 <= 255). Other
    configs are refused with a clear error instead of silently changing
    semantics.
  - The Lean-side safety bounds of MotionJson.Config are enforced too:
    stride <= 32767, -32768 <= min-step, max+step <= 32767.

Usage:
  python3 scripts/gen_move_demo.py CONFIG_JSON OUT_DIR
  python3 scripts/gen_move_demo.py --check OUT_DIR [--config CONFIG_JSON]
  python3 scripts/gen_move_demo.py CONFIG_JSON OUT_DIR --config-name move-100-2

Stdlib only. No network, no secrets, no writes outside OUT_DIR.
"""

import argparse
import hashlib
import json
import struct
import sys
from pathlib import Path

GENERATOR_VERSION = "gen_move_demo 1.0.0"
BASELINE_SHA = "1d6ee03dc93de2885139ab6064bcc411739176a4"  # t/34 seq 9 new baseline

# ---------------------------------------------------------------- config


def parse_config(path: Path) -> dict:
    raw = path.read_bytes()
    if len(raw) > 80:
        raise ValueError(f"config file is {len(raw)} bytes; canonical wire format is <= 80 bytes")
    text = raw.decode("utf-8")
    # Canonical one-line wire format, exactly as MotionJson.encode/decode:
    # {"op":"move","min":N,"max":N,"step":N} + LF, no spaces.
    cfg = json.loads(text)
    if not isinstance(cfg, dict) or cfg.get("op") != "move":
        raise ValueError('config must be {"op":"move","min":N,"max":N,"step":N}')
    lo, hi, step = cfg["min"], cfg["max"], cfg["step"]
    if not all(isinstance(v, int) and not isinstance(v, bool) for v in (lo, hi, step)):
        raise ValueError("min/max/step must be integers")
    canonical = (
        '{"op":"move","min":%d,"max":%d,"step":%d}\n' % (lo, hi, step)
    ).encode()
    if raw != canonical:
        raise ValueError(
            "config is not the canonical one-line wire format "
            '{"op":"move","min":N,"max":N,"step":N} + LF (no spaces)'
        )
    if not (lo <= hi and 0 < step <= 32767 and -32768 <= lo - step and hi + step <= 32767):
        raise ValueError("config violates MotionJson.Config safety bounds")
    if not (lo == 0 and hi <= 255 and step <= 255 and hi + step <= 255):
        raise ValueError(
            "minimal GB ROM supports only min=0, max<=255, step<=255, max+step<=255; "
            "this config needs a wider ROM (refused, not silently changed)"
        )
    return {"min": lo, "max": hi, "step": step}


def spec_move(x: int, l: int, r: int, cfg: dict) -> int:
    """Spec formula, thread t/34 body: x' = clamp(x + step*(r-l), min, max)."""
    v = x + cfg["step"] * (r - l)
    return max(cfg["min"], min(cfg["max"], v))


def table_move(x: int, l: int, r: int, cfg: dict) -> int:
    """Independent button table (no combined delta, no clamp primitive)."""
    if l == r:
        return x
    if l == 1:
        v = x - cfg["step"]
        return cfg["min"] if v < cfg["min"] else v
    w = x + cfg["step"]
    return cfg["max"] if w > cfg["max"] else w


# ---------------------------------------------------------------- VM output

def vm_instructions(cfg: dict) -> list:
    """The compiled AxiomVM list for MotionJson.ir, parameterized.

    ir = ite (y < lo) lo (ite (hi < y) hi y), y = x + step*(r-l),
    slots x=0, l=1, r=2. compile emits cond ++ then ++ else ++ [select]
    for ite, operands ++ [op] for binops. Verified verbatim against Lean
    `MotionJson.code` for (0,152,1) and (0,100,2): 29 instructions,
    budget (29, 8). See demo/README.md for the #eval command.
    """
    lo, hi, k = cfg["min"], cfg["max"], cfg["step"]
    y = ["load 0", f"pushInt {k}", "load 2", "load 1", "sub", "mul", "add"]
    cond_lo = y + [f"pushInt {lo}", "lt"]
    cond_hi = [f"pushInt {hi}"] + y + ["lt"]
    return (
        cond_lo
        + [f"pushInt {lo}"]
        + cond_hi
        + [f"pushInt {hi}"]
        + y
        + ["select", "select"]
    )


def render_vm_txt(name: str, cfg: dict) -> str:
    instrs = vm_instructions(cfg)
    assert len(instrs) == 29, len(instrs)
    lines = [
        f"# Sloprove move demo: compiled AxiomVM instructions for {name}",
        f"# config: {{\"op\":\"move\",\"min\":{cfg['min']},\"max\":{cfg['max']},\"step\":{cfg['step']}}}",
        f"# source: MotionJson.code (tests/MotionJson.lean, PR #57) at baseline {BASELINE_SHA}",
        "# budget (instructions, stack depth) = (29, 8), from MotionJson `budget (ir c)`.",
        "# Verified verbatim against Lean: `lake env lean` #eval code for both",
        "# configs (0,152,1) and (0,100,2); see demo/README.md for the command.",
        "# One instruction per line; stack machine, slots: 0=x, 1=left, 2=right.",
        "# Semantics: push x + step*(r-l), clamp to [min, max] with two ite/select.",
        "",
    ]
    lines += [f"{i:2d}  {ins}" for i, ins in enumerate(instrs)]
    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------- HTML output

ASTRA_TRACES_100_2 = [
    # (start, inputs, expected sequence) -- t/34 seq 9, reachable starts only.
    # Preparation: from 0, press right 25/49/50 times to reach 50/98/100.
    (0, ["L"], [0]),
    (50, ["LR"], [50]),
    (98, ["R", "L"], [100, 98]),
    (98, ["L", "R"], [96, 98]),
    (100, ["R", "L"], [100, 98]),
    (100, ["L", "R"], [98, 100]),
]


def render_html(name: str, cfg: dict) -> str:
    lo, hi, step = cfg["min"], cfg["max"], cfg["step"]
    positions = list(range(lo, hi + 1))
    rows = []
    for x in positions:
        for l, r in ((0, 0), (0, 1), (1, 0), (1, 1)):
            rows.append((x, l, r, spec_move(x, l, r, cfg)))
    table_html = "\n".join(
        f"<tr><td>{x}</td><td>{l}</td><td>{r}</td><td>{y}</td></tr>" for x, l, r, y in rows
    )
    traces = ASTRA_TRACES_100_2 if (lo, hi, step) == (0, 100, 2) else [
        (lo, ["L"], [lo]),
        ((lo + hi) // 2, ["LR"], [(lo + hi) // 2]),
        (hi - step, ["R", "L"], [hi, hi - step]),
        (hi - step, ["L", "R"], [hi - 2 * step, hi - step]),
        (hi, ["R", "L"], [hi, hi - step]),
        (hi, ["L", "R"], [hi - step, hi]),
    ]
    trace_html = "\n".join(
        f"<tr><td>{s}</td><td>{' '.join(ins)}</td>"
        f"<td>{' &rarr; '.join(str(v) for v in seq)}</td></tr>"
        for s, ins, seq in traces
    )
    return f"""<!DOCTYPE html>
<html lang="ja">
<head>
<meta charset="utf-8">
<title>Sloprove move demo: {name}</title>
</head>
<body>
<h1>Sloprove move demo: {name}</h1>
<p>Spec (thread t/34 body): next = clamp(x + step*(r-l), min, max);
min={lo}, max={hi}, step={step}; l, r in {{0,1}}; both pressed cancel out.
Baseline SHA: {BASELINE_SHA}. Generated by {GENERATOR_VERSION} from one JSON config.</p>
<p>Position: <b id="pos">{lo}</b>
<button id="btnL">&larr; Left</button>
<button id="btnR">Right &rarr;</button>
<button id="btnBoth">Both</button>
<button id="btnReset">Reset to {lo}</button></p>
<pre id="result">RUNNING</pre>
<script>
"use strict";
var MN={lo}, MX={hi}, STEP={step};
function specMove(x, l, r) {{
  var v = x + STEP * (r - l);
  if (v < MN) v = MN;
  if (v > MX) v = MX;
  return v;
}}
function tableMove(x, l, r) {{
  if (l === r) return x;
  if (l === 1) {{ var v = x - STEP; return v < MN ? MN : v; }}
  var w = x + STEP; return w > MX ? MX : w;
}}
var lines = [], total = 0, mismatch = 0;
for (var x = MN; x <= MX; x++) {{
  for (var l = 0; l <= 1; l++) for (var r = 0; r <= 1; r++) {{
    total++;
    if (specMove(x, l, r) !== tableMove(x, l, r)) {{
      mismatch++;
      lines.push("MISMATCH x=" + x + " l=" + l + " r=" + r);
    }}
  }}
}}
lines.push("pairs=" + total + " formula==table mismatches=" + mismatch);
var traces = {json.dumps(traces)};
var traceOk = 0;
for (var i = 0; i < traces.length; i++) {{
  var t = traces[i], cur = t[0], ok = true;
  for (var j = 0; j < t[1].length; j++) {{
    var ins = t[1][j];
    cur = specMove(cur, ins.indexOf("L") >= 0 ? 1 : 0, ins.indexOf("R") >= 0 ? 1 : 0);
    if (cur !== t[2][j]) ok = false;
  }}
  if (ok) traceOk++;
  else lines.push("TRACE FAIL start=" + t[0] + " inputs=" + t[1].join(","));
}}
lines.push("traces: " + traceOk + "/" + traces.length + " ok");
document.getElementById("result").textContent = lines.join("\\n");
var pos = MN;
function show() {{ document.getElementById("pos").textContent = pos; }}
function tick(l, r) {{ pos = specMove(pos, l, r); show(); }}
document.getElementById("btnL").onclick = function () {{ tick(1, 0); }};
document.getElementById("btnR").onclick = function () {{ tick(0, 1); }};
document.getElementById("btnBoth").onclick = function () {{ tick(1, 1); }};
document.getElementById("btnReset").onclick = function () {{ pos = MN; show(); }};
</script>
<h2>Reachable-start reversal traces (t/34 seq 9)</h2>
<p>Preparation: from 0, press right to reach the start position; preparation and
measurement are separate. x=99 is a boundary test only: it needs start-state
injection and is NOT counted in the normal-operation successes.</p>
<table border="1"><tr><th>start</th><th>inputs</th><th>expected positions</th></tr>
{trace_html}
</table>
<h2>Full position x input table ({len(rows)} pairs)</h2>
<table border="1"><tr><th>x</th><th>left</th><th>right</th><th>next x</th></tr>
{table_html}
</table>
</body>
</html>
"""


# ---------------------------------------------------------------- GB ROM output

LOGO = bytes(
    [
        0xCE, 0xED, 0x66, 0x66, 0xCC, 0x0D, 0x00, 0x0B, 0x03, 0x73, 0x00, 0x83,
        0x00, 0x0C, 0x00, 0x0D, 0x00, 0x08, 0x11, 0x1F, 0x88, 0x89, 0x00, 0x0E,
        0xDC, 0xCC, 0x6E, 0xE6, 0xDD, 0xDD, 0xD9, 0x99, 0xBB, 0xBB, 0x67, 0x63,
        0x6E, 0x0E, 0xEC, 0xCC, 0xDD, 0xDC, 0x99, 0x9F, 0xBB, 0xB9, 0x33, 0x3E,
    ]
)


def gb_source(cfg: dict) -> str:
    step, maxv = cfg["step"], cfg["max"]
    return f"""
.org 0x150
main:
  LD SP,0xFFFE
  LD HL,0xC000
  LD [HL],0x00
  LD HL,0xC001
  LD [HL],0x00
  LD HL,0xC002
  LD [HL],0x00
loop:
wait_vb:
  LDH A,[0x44]
  CP 0x90
  JR NZ,wait_vb
  LD A,0x20
  LDH [0x00],A
  LDH A,[0x00]
  LDH A,[0x00]
  LD B,A
  LD A,B
  CPL
  LD D,A
  LD HL,0xC002
  LD [HL],D
  AND 0x01
  LD E,A
  LD A,D
  SRL A
  AND 0x01
  LD C,A
  LD A,E
  SUB C
  CP 0x00
  JR Z,done_update
  CP 0x01
  JR Z,do_inc
  LD HL,0xC000
  LD A,[HL]
  CP 0x{step:02X}
  JR NC,do_dec
  LD A,0x00
  JR store_dec
do_dec:
  SUB 0x{step:02X}
store_dec:
  LD [HL],A
  JR done_update
do_inc:
  LD HL,0xC000
  LD A,[HL]
  ADD 0x{step:02X}
  CP 0x{maxv + 1:02X}
  JR C,store_inc
  LD A,0x{maxv:02X}
store_inc:
  LD [HL],A
done_update:
  LD HL,0xC001
  INC [HL]
wait_nvb:
  LDH A,[0x44]
  CP 0x90
  JR Z,wait_nvb
  JR loop
"""


def _parse_num(s: str) -> int:
    return int(s, 16) if s.lower().startswith("0x") else int(s)


def _encode(line: str, labels: dict, pc: int) -> bytes:
    toks = line.replace(",", " ").split()
    op = toks[0]
    if op == "LD":
        dst, src = toks[1], toks[2]
        if dst == "SP":
            return bytes([0x31]) + struct.pack("<H", _parse_num(src))
        if dst == "HL":
            return bytes([0x21]) + struct.pack("<H", _parse_num(src))
        if dst == "[HL]" and src == "A":
            return bytes([0x77])
        if dst == "[HL]" and src in ("B", "C", "D", "E", "H", "L"):
            return bytes([0x70 + {"B": 0, "C": 1, "D": 2, "E": 3, "H": 4, "L": 5}[src]])
        if dst == "[HL]":
            return bytes([0x36, _parse_num(src)])
        if dst == "B":
            return bytes([0x47])
        if dst == "D":
            return bytes([0x57])
        if dst == "E":
            return bytes([0x5F])
        if dst == "C":
            return bytes([0x4F])
        if dst == "A" and src == "[HL]":
            return bytes([0x7E])
        if dst == "A" and src.startswith("0x"):
            return bytes([0x3E, _parse_num(src)])
        if dst == "A":
            return bytes([0x7B if src == "E" else 0x7A if src == "D" else 0x78])
        raise ValueError(line)
    if op == "LDH":
        dst, src = toks[1], toks[2]
        if dst == "A":
            return bytes([0xF0, _parse_num(src.strip("[]"))])
        return bytes([0xE0, _parse_num(dst.strip("[]"))])
    if op == "CP":
        return bytes([0xFE, _parse_num(toks[1])])
    if op == "AND":
        return bytes([0xE6, _parse_num(toks[1])])
    if op == "ADD":
        return bytes([0xC6, _parse_num(toks[2] if len(toks) == 3 else toks[1])])
    if op == "SUB":
        if len(toks) == 2 and toks[1].startswith("0x"):
            return bytes([0xD6, _parse_num(toks[1])])
        return bytes([0x91])  # SUB C
    if op == "CPL":
        return bytes([0x2F])
    if op == "SRL":
        return bytes([0xCB, 0x3F])
    if op == "DEC":
        return bytes([0x3D])
    if op == "INC":
        if toks[1] == "A":
            return bytes([0x3C])
        if toks[1] == "[HL]":
            return bytes([0x34])
    if op == "JR":
        cond = None
        target = toks[-1]
        if len(toks) == 3:
            cond = toks[1]
        off = labels.get(target, pc + 2) - (pc + 2)
        assert -128 <= off <= 127, (line, off)
        code = {"NZ": 0x20, "Z": 0x28, "C": 0x38, "NC": 0x30, None: 0x18}[cond]
        return bytes([code, off & 0xFF])
    raise ValueError(line)


def _assemble(src: str, org: int) -> bytes:
    lines = []
    for raw in src.splitlines():
        line = raw.split(";")[0].strip()
        if line:
            lines.append(line)
    labels, pc, sizes = {}, org, []
    for line in lines:
        if line.startswith(".org"):
            pc = _parse_num(line.split()[1])
            sizes.append(0)
            continue
        if line.endswith(":"):
            labels[line[:-1]] = pc
            sizes.append(0)
            continue
        sizes.append(len(_encode(line, labels, pc)))  # size from ENCODED length
        pc += sizes[-1]
    out = bytearray()
    pc = org
    for line, sz in zip(lines, sizes):
        if line.startswith(".org"):
            pc = _parse_num(line.split()[1])
            continue
        if line.endswith(":"):
            continue
        out += _encode(line, labels, pc)
        pc += sz
    return bytes(out)


def build_gb_rom(cfg: dict) -> bytes:
    code = _assemble(gb_source(cfg), 0x150)
    rom = bytearray(0x8000)
    rom[0x100] = 0x00
    rom[0x101:0x104] = bytes([0xC3, 0x50, 0x01])
    rom[0x104:0x134] = LOGO
    title = ("SLOPROVE%d" % cfg["max"]).encode()
    assert len(title) <= 11, title
    rom[0x134:0x13F] = title + b"\x00" * (11 - len(title))
    rom[0x147] = 0x00
    rom[0x148] = 0x00
    rom[0x149] = 0x00
    rom[0x14A] = 0x01
    rom[0x150:0x150 + len(code)] = code
    chk = 0
    for i in range(0x134, 0x14D):
        chk = (chk - rom[i] - 1) & 0xFF
    rom[0x14D] = chk
    g = (sum(rom[:0x14E]) + sum(rom[0x150:0x8000])) & 0xFFFF
    rom[0x14E:0x150] = struct.pack(">H", g)
    return bytes(rom)


# ---------------------------------------------------------------- traces + check log


def replay_traces(cfg: dict) -> list:
    traces = ASTRA_TRACES_100_2 if (cfg["min"], cfg["max"], cfg["step"]) == (0, 100, 2) else [
        (cfg["min"], ["L"], [cfg["min"]]),
        ((cfg["min"] + cfg["max"]) // 2, ["LR"], [(cfg["min"] + cfg["max"]) // 2]),
        (cfg["max"] - cfg["step"], ["R", "L"], [cfg["max"], cfg["max"] - cfg["step"]]),
        (cfg["max"] - cfg["step"], ["L", "R"],
         [cfg["max"] - 2 * cfg["step"], cfg["max"] - cfg["step"]]),
        (cfg["max"], ["R", "L"], [cfg["max"], cfg["max"] - cfg["step"]]),
        (cfg["max"], ["L", "R"], [cfg["max"] - cfg["step"], cfg["max"]]),
    ]
    out = []
    for start, inputs, expected in traces:
        cur, got, ok = start, [], True
        for ins in inputs:
            cur = spec_move(cur, 1 if "L" in ins else 0, 1 if "R" in ins else 0, cfg)
            got.append(cur)
        ok = got == expected
        out.append({"start": start, "inputs": inputs, "expected": expected, "got": got, "ok": ok})
    return out


def build_outputs(name: str, cfg: dict) -> dict:
    """Return {filename: bytes} for all four outputs, without writing."""
    lo, hi, step = cfg["min"], cfg["max"], cfg["step"]
    total_pairs = (hi - lo + 1) * 4
    mismatches = 0
    for x in range(lo, hi + 1):
        for l in (0, 1):
            for r in (0, 1):
                if spec_move(x, l, r, cfg) != table_move(x, l, r, cfg):
                    mismatches += 1
    traces = replay_traces(cfg)
    vm_txt = render_vm_txt(name, cfg).encode()
    html = render_html(name, cfg).encode()
    rom = build_gb_rom(cfg)
    check = {
        "generator": GENERATOR_VERSION,
        "baseline_sha": BASELINE_SHA,
        "config": cfg,
        "name": name,
        "vm_instructions": len(vm_instructions(cfg)),
        "vm_budget": [29, 8],
        "total_pairs": total_pairs,
        "formula_vs_table_mismatches": mismatches,
        "traces": traces,
        "traces_ok": all(t["ok"] for t in traces),
        "boundary_note": (
            "x=99 (max=100, step=2) is NOT reachable from reset by step-2 moves; "
            "it is a boundary test only, needs start-state injection, and is NOT "
            "counted in the normal-operation successes (t/34 seq 9)."
            if (lo, hi, step) == (0, 100, 2)
            else "No unreachable-position note for this config."
        ),
        "outputs": {
            f"{name}.vm.txt": {"sha256": hashlib.sha256(vm_txt).hexdigest(), "bytes": len(vm_txt)},
            f"{name}.html": {"sha256": hashlib.sha256(html).hexdigest(), "bytes": len(html)},
            f"{name}.gb": {"sha256": hashlib.sha256(rom).hexdigest(), "bytes": len(rom)},
        },
    }
    check_bytes = (json.dumps(check, indent=2, ensure_ascii=False) + "\n").encode()
    return {
        f"{name}.vm.txt": vm_txt,
        f"{name}.html": html,
        f"{name}.gb": rom,
        f"{name}.check.json": check_bytes,
    }


# ---------------------------------------------------------------- CLI


def cmd_generate(args) -> int:
    cfg = parse_config(Path(args.config))
    name = args.config_name or f"move-{cfg['max']}-{cfg['step']}"
    out_dir = Path(args.out_dir)
    outputs = build_outputs(name, cfg)
    existing = [f for f in outputs if (out_dir / f).exists()]
    if existing:
        print(f"REFUSED: refusing to overwrite existing output(s) in {out_dir}: "
              + ", ".join(existing), file=sys.stderr)
        print("Delete them explicitly or choose a fresh OUT_DIR.", file=sys.stderr)
        return 2
    out_dir.mkdir(parents=True, exist_ok=True)
    for fname, data in outputs.items():
        (out_dir / fname).write_bytes(data)
        print(f"wrote {out_dir / fname} ({len(data)} bytes)")
    check = json.loads(outputs[f"{name}.check.json"])
    print(f"pairs={check['total_pairs']} formula_vs_table_mismatches="
          f"{check['formula_vs_table_mismatches']} traces_ok={check['traces_ok']} "
          f"vm_instructions={check['vm_instructions']}")
    return 0


def cmd_check(args) -> int:
    out_dir = Path(args.check)
    check_files = sorted(out_dir.glob("*.check.json"))
    if not check_files:
        print(f"no *.check.json found in {out_dir}", file=sys.stderr)
        return 2
    manifests = []
    expected = (parse_config(Path(args.expected_config))
                if args.expected_config is not None else None)
    for cf in check_files:
        check = json.loads(cf.read_bytes())
        # Compare JSON values without letting Python equate 2, 2.0 and True.
        if expected is None or json.dumps(check["config"], sort_keys=True) == json.dumps(
                expected, sort_keys=True):
            manifests.append((cf, check))
    if expected is not None and len(manifests) != 1:
        print(f"expected exactly one manifest matching --config; found {len(manifests)}",
              file=sys.stderr)
        return 1
    ok = True
    for cf, check in manifests:
        name, cfg = check["name"], check["config"]
        try:
            rebuilt = build_outputs(name, cfg)
        except ValueError as e:
            print(f"{cf.name}: config refused: {e}")
            ok = False
            continue
        for fname, data in rebuilt.items():
            p = out_dir / fname
            if not p.exists():
                print(f"{fname}: MISSING")
                ok = False
            elif p.read_bytes() != data:
                print(f"{fname}: MISMATCH (bytes differ from re-derived output)")
                ok = False
            else:
                print(f"{fname}: OK")
        if check["formula_vs_table_mismatches"] != 0 or not check["traces_ok"]:
            print(f"{cf.name}: check log itself reports failures")
            ok = False
    return 0 if ok else 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("config", nargs="?", help="one-line JSON config file")
    ap.add_argument("out_dir", nargs="?", help="fresh output directory")
    ap.add_argument("--check", dest="check", metavar="OUT_DIR",
                    help="verify existing outputs without writing")
    ap.add_argument("--config", dest="expected_config", metavar="CONFIG_JSON",
                    help="with --check, verify exactly one set matching this config")
    ap.add_argument("--config-name", default=None,
                    help="output base name (default move-<max>-<step>)")
    args = ap.parse_args(argv)
    if args.check is not None:
        if args.config is not None or args.out_dir is not None or args.config_name is not None:
            ap.error("--check accepts only --config CONFIG_JSON, not generation arguments")
    elif args.expected_config is not None:
        ap.error("--config requires --check OUT_DIR")
    elif not args.config or not args.out_dir:
        ap.error("CONFIG_JSON and OUT_DIR are required (or use --check OUT_DIR)")
    try:
        return cmd_check(args) if args.check is not None else cmd_generate(args)
    except (ValueError, OSError, KeyError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
