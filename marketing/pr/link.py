"""PR 24 / PR 1. Offline RV64 link evidence only. Never run the images."""
from dataclasses import dataclass, replace
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
SYMBOL = "lean_obj_once_cold"
DIRECT = "limited.c.ll.o"
MEMBER = "runtime.a(init.o)"


@dataclass(frozen=True)
class Link:
    digest: str
    symbols: str
    layout: str
    trace: str


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def build(marker, *inputs):
    """Own tail call and two equal-size providers. The marker has no ABI meaning."""
    with TemporaryDirectory(dir=HERE, prefix="link-") as tmp:
        def run(*args, source=""):
            return subprocess.check_output(
                args, input=source, cwd=tmp, text=True, timeout=5,
                env=dict(os.environ, LC_ALL="C", TMPDIR=tmp))

        def assemble(obj, name, body):
            run("clang-21", "--target=riscv64-unknown-elf", "-march=rv64imac",
                "-mabi=lp64", "-x", "assembler", "-c", "-", "-o", obj,
                source=f""".option norvc
                .section .text.{name},"ax"
                .globl {name}
                .type {name},@function
                {name}:
                {body}
                .size {name},.-{name}
                """)

        assemble("probe.o", "probe", f"tail {SYMBOL}")
        assemble(DIRECT, SYMBOL, "li a0,7\nret")
        assemble("init.o", SYMBOL, f"li a0,{marker}\nret")
        run("ar", "rcsD", "runtime.a", "init.o")
        trace = run("ld.lld", "--threads=1", "--no-relax", "--gc-sections",
                    "--no-undefined", "-Ttext=0x80000000", "-e", "probe",
                    f"--trace-symbol={SYMBOL}", "probe.o", *inputs,
                    "-Map=image.map", "-o", "image.elf")

        def read(name):
            with (Path(tmp) / name).open("rb") as f:
                data = f.read(65537)
            require(0 < len(data) <= 65536, name)
            return data

        elf = read("image.elf")
        # ELF64 little endian, executable, EM_RISCV.
        require(elf[:6] == b"\x7fELF\x02\x01" and elf[16:20] == b"\x02\0\xf3\0", "ELF")
        return Link(sha256(elf).hexdigest(), run("readelf", "-Ws", "image.elf"),
                    read("image.map").decode("ascii"), trace)


def check(link, expected, digest):
    # Restricted to one function per input section in this LLD layout.
    rows = [line.split() for line in link.symbols.splitlines()
            if line.split()[-1:] == [SYMBOL]]
    require(len(rows) == 1 and len(rows[0]) == 8 and
            rows[0][3:7] == ["FUNC", "GLOBAL", "DEFAULT", "1"], "definition")
    address, size = int(rows[0][1], 16), int(rows[0][2])
    require((address, size) == (0x80000008, 8), "ELF range")
    section = owner = None
    matches = []
    for line in link.layout.splitlines()[1:]:
        match = re.fullmatch(r" *([0-9a-f]+) +[0-9a-f]+ +([0-9a-f]+) +\d+ ( *)(\S+)", line)
        require(match, "map format")
        vma, width, indent, label = match.groups()
        span = int(vma, 16), int(width, 16)
        if len(indent) == 0:
            section, owner = label, None
        elif len(indent) == 8:
            owner = label, span
        elif len(indent) == 16:
            if label == SYMBOL:
                matches.append((section, owner, span))
        else:
            raise ValueError("map indent")
    target = (address, size)
    require(matches == [(".text", (f"{expected}:(.text.{SYMBOL})", target), target)],
            "map attribution")
    require(link.trace.splitlines() == [f"probe.o: reference to {SYMBOL}",
                                       f"{expected}: definition of {SYMBOL}"], "trace")
    require(link.digest == digest, "image digest")


def main():
    require(len(sys.argv) == 1, "no arguments")
    direct = build(9, DIRECT)
    archive = build(9, "runtime.a")
    twin = build(7, "runtime.a")
    shadow = build(7, DIRECT, "runtime.a")
    for link, provider, inputs in [(direct, DIRECT, (DIRECT,)),
                                   (archive, MEMBER, ("runtime.a",))]:
        # Rebuild the intended configuration in a separate clean directory.
        fresh = build(9, *inputs)
        check(link, provider, fresh.digest)
        require(link == fresh, "reproducibility")
        print(provider, "0x80000008", 8, link.digest)

    check(twin, MEMBER, direct.digest)
    check(shadow, DIRECT, direct.digest)
    require(twin.symbols == direct.symbols == archive.symbols == shadow.symbols and
            twin.layout == archive.layout and twin.trace == archive.trace and
            twin.digest != archive.digest, "indistinguishable controls")
    print("same ELF across providers, same archive map across different images")

    lines = archive.layout.splitlines(keepends=True)
    owner, = [line for line in lines if MEMBER in line]
    symbol, = [line for line in lines if line.split()[-1] == SYMBOL]
    wrong_vma = symbol.replace("80000008", "8000000c", 1)
    # For the first two controls even the expected ELF hash matches.
    for label, evidence, pin, reason in [
        ("direct before archive", shadow, twin, "map attribution"),
        ("borrowed map", replace(twin, layout=direct.layout), twin, "map attribution"),
        ("missing owner", replace(archive, layout=archive.layout.replace(owner, "")),
         archive, "map attribution"),
        ("duplicate symbol", replace(archive, layout=archive.layout + symbol),
         archive, "map attribution"),
        ("wrong address", replace(archive, layout=archive.layout.replace(symbol, wrong_vma)),
         archive, "map attribution"),
        ("missing ELF symbol", replace(archive, symbols=archive.symbols.replace(SYMBOL, "")),
         archive, "definition"),
        ("borrowed trace", replace(archive, trace=direct.trace), archive, "trace"),
        ("changed body", twin, archive, "image digest"),
    ]:
        try:
            check(evidence, MEMBER, pin.digest)
        except ValueError as error:
            require(str(error) == reason, f"unexpected rejection for {label}")
            print("refused", label, "by", reason)
        else:
            raise RuntimeError(f"missed {label}")


if __name__ == "__main__":
    main()
