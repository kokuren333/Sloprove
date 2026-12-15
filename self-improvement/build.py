"""Build the pinned proof closure and guest images in a disposable lane directory."""
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
from guest import caller
from plan import SOURCE, MIN_I64, MAX_I64, bounded_source, parse

LANE = Path(__file__).resolve().parent
ROOT = LANE.parent
BLOCKS = (bytes.fromhex("930570003325b500"), bytes.fromhex("13257500"))
SNAPSHOT = "42a32791e6a4e162545fad807e285998a512f19a"
REPEATED = (6, 6, 7, 7, 6, 6)


def hit_masks(row):
    cold = sum(1 << i for i in range(1, len(row)) if row[i] == row[i-1])
    return cold, cold | int(row[0] == row[-1])


@dataclass(frozen=True)
class Trial:
    mode: str
    rows: tuple
    plan: bytes = b""
    source: str = SOURCE
    runs: int = 4
    audit: bool = False
    inject: bool = False
    policy: int = 1
    live: bool = False
    fuel: int = 2
    probe: str = ""

    def slots(self):
        bounded_source(self.source)
        if type(self.policy) is not int or self.policy != 1:
            raise ValueError("stale application policy")
        if self.probe not in ("", "clean", "single", "compound") or (
                self.probe and (self.mode not in ("periodic", "memo") or len(self.rows) != 1 or
                                (self.mode == "memo" and self.rows != (REPEATED,)) or
                                self.runs != 4 or not self.audit or self.inject)):
            raise ValueError("invalid recovery probe")
        if (not 1 <= len(self.rows) <= 4 or
                any(not 1 <= len(row) <= 64 or
                    any(type(x) is not int or not MIN_I64 <= x <= MAX_I64 for x in row)
                    for row in self.rows)):
            raise ValueError("invalid stream")
        if self.mode == "periodic":
            return parse(self.plan, live=self.live, fuel=self.fuel)
        # Static controls have no model plan. Use the pair as the count
        # oracle for the hot switch, whose sequence is checked by tracing.
        if (self.mode not in ("profile", "reference", "compact", "hot", "memo") or self.plan
                or self.live is not False or type(self.fuel) is not int or self.fuel != 2):
            raise ValueError("invalid control")
        return bytes([int(self.mode in ("compact", "memo"))])


@dataclass(frozen=True)
class Artifact:
    path: Path
    sha256: str
    binding: str


def bind(digest, trial):
    # The ELF covers code, read-only inputs and the actual padded slot IDs.
    fields = [SNAPSHOT, "count_lt", 7, digest]
    if trial is not None:
        fields.extend([trial.policy, trial.source, trial.mode, trial.plan.hex(),
                       trial.live, trial.fuel, trial.rows, trial.runs, trial.audit, trial.inject])
        if trial.probe:
            fields.append(trial.probe)
    return hashlib.sha256(json.dumps(fields, separators=(",", ":")).encode("ascii")).hexdigest()


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def command(*argv, timeout=60, env=None):
    return subprocess.check_output(argv, cwd=ROOT, stdin=subprocess.DEVNULL,
                                   timeout=timeout, text=True, env=env)


def prove(tmp):
    # No Lake state, shared caches, or generated Lean source.
    env = dict(os.environ, LEAN_PATH=str(tmp))
    built = set()

    def lean(*args):
        return command("lean", "-DwarningAsError=true", *args, env=env)

    def compile_module(name):
        if name in built:
            return
        source_root = {"AxiomLang": ROOT / "src", "AxiomVM": ROOT / "src",
                       "AxiomProofs": ROOT / "proofs"}.get(name.split(".")[0], LANE)
        rel = Path(*name.split("."))
        source = (source_root / rel).with_suffix(".lean")
        for dep in re.findall(r"^import (\w+(?:\.\w+)*)$", source.read_text(), re.M):
            compile_module(dep)
        out = (tmp / rel).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        lean("-R", source_root, "-o", out, source)
        built.add(name)

    compile_module("RollProof")
    emitted = lean("--run", "runtime/Emit.lean", "COUNT_LT 7")
    match = re.fullmatch(r"BLOCKS (\[[0-9, ]+\]) (\[[0-9, ]+\])\n", emitted)
    check(match, "bad emitter response")
    blocks = tuple(bytes(json.loads(group)) for group in match.groups())
    check(blocks == BLOCKS, "block mismatch")
    for name, block in zip(("original", "compact"), blocks):
        (tmp / (name + ".S")).write_text(".text\n" + assemble_data(name, block, 4) + "ret\n")
    return len(built)


def replay_model(tmp, trial):
    slots, rows = trial.slots(), trial.rows
    memo = trial.mode == "memo"
    result = command("lean", "-DwarningAsError=true", "--run", LANE / "Replay.lean",
                     trial.source, "memo" if memo else "".join(map(str, slots)),
                     *(",".join(map(str, row)) for row in rows),
                     env=dict(os.environ, LEAN_PATH=str(tmp)))
    if result == "REFUSED\n":
        raise ValueError("Lean refused typed predicate")
    header = f"BLOCKS {list(BLOCKS[0])} {list(BLOCKS[1])}"
    expected = [header]
    for row in rows:
        fields = [sum(x < 7 for x in row)]
        if memo:
            fields.extend(hit_masks(row))
        expected.append(" ".join(map(str, fields)))
    check(trial.source == SOURCE and result.splitlines() == expected,
          "Lean replay disagrees with intent")
    return slots


def assemble_data(label, data, alignment=8):
    return f".balign {alignment}\n.globl {label}\n{label}:\n.byte " + ",".join(map(str, data)) + "\n"


def image(tmp, trial=None):
    ops = {"original": BLOCKS[0], "compact": BLOCKS[1]}
    data = {}
    source = ROOT / "runtime/kernel.c"
    if trial is not None:
        slots = replay_model(tmp, trial)
        mode, rows = trial.mode, trial.rows
        source = tmp / "caller.S"
        source.write_text(caller(mode, len(rows), trial.runs, trial.audit, trial.inject, trial.probe))
        data["rows"] = b"".join(struct.pack("<Q64q", len(row), *row, *([0]*(64-len(row))))
                                for row in rows)
        if mode == "periodic":
            check(1 <= len(slots) <= 8 and max(slots) <= 1, "invalid internal plan")
            data["plan"] = struct.pack("<B8s", len(slots), slots)
        if mode in ("reference", "profile"):
            del ops["compact"]
    return link(tmp, source, ops, data, trial)


def link(tmp, source, ops, data, trial=None):
    sources = [ROOT / "runtime/boot.S", source, *(tmp / (k + ".S") for k in ops)]
    if data:
        asm = tmp / "fixtures.S"
        asm.write_text('.section .rodata,"a",@progbits\n'
                       + "".join(assemble_data(k, v) for k, v in data.items()))
        sources.append(asm)
    objects = []
    for src in sources:
        obj = tmp / (src.stem + ".o")
        command("clang-21", "--target=riscv64-unknown-elf", "-march=rv64im_zicsr",
                "-mabi=lp64", "-mcmodel=medany", "-mno-relax", "-Os", "-ffreestanding",
                "-fno-builtin", "-fno-stack-protector", "-Wall", "-Wextra", "-Werror",
                "-c", src, "-o", obj, env=dict(os.environ, TMPDIR=str(tmp)))
        objects.append(obj)
    elf, flat = tmp / "guest.elf", tmp / "image.bin"
    command("ld.lld", "-m", "elf64lriscv", "--no-relax", "-T", "runtime/image.ld",
            *objects, "-o", elf)
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    command("llvm-objcopy", "-O", "binary", elf, flat)
    blob = flat.read_bytes()
    symbols = {name: (int(addr, 16) - 0x80000000, kind)
               for addr, kind, name in re.findall(r"^([\da-f]+) (\w) (\S+)$",
                                                 command("llvm-nm", elf), re.M)}
    for name, block in ops.items():
        offset, kind = symbols[name]
        check(kind == "T" and offset % 4 == 0 and
              blob.startswith(block + bytes.fromhex("67800000"), offset), "bad linked block")
    for name, payload in data.items():
        offset, kind = symbols[name]
        check(kind == "R" and offset % 8 == 0 and blob.startswith(payload, offset),
              "bad read-only fixture")
    end, bss, stack = (symbols[name][0] for name in ("image_end", "bss_end", "stack_top"))
    check(len(blob) == end <= bss and stack - bss == 4096 and stack <= 16384, "bad layout")
    return Artifact(elf, digest, bind(digest, trial)), end, stack


def verify(artifact, trial):
    if trial is not None:
        trial.slots()
    digest = hashlib.sha256(artifact.path.read_bytes()).hexdigest()
    if digest != artifact.sha256 or bind(digest, trial) != artifact.binding:
        raise ValueError("artifact or checked request changed")


def boot(artifact, trial=None):
    verify(artifact, trial)
    return command("qemu-system-riscv64", "-machine", "virt", "-bios", "none",
                   "-accel", "tcg", "-icount", "shift=0,sleep=off", "-smp", "1",
                   "-m", "32M", "-nodefaults", "-display", "none", "-monitor", "none",
                   "-serial", "stdio", "-nic", "none", "-kernel", artifact.path, timeout=12)
