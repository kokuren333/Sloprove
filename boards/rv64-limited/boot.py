"""One Linux/TCG cold start of the pinned, instrumented RV64 image."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import selectors
import subprocess
import sys
from time import monotonic_ns

ELF = "0ab277e203e18f70c3186fa4c91ea81e3df1e13739cdefeacaec4710c710336d"
UART = "d13c95080b3c2666489e81518607977c13935fff582459345233e04fce2cfcb0"
CMD = ("qemu-system-riscv64 -machine virt -accel tcg -smp 1 -m 128M -bios none "
       "-kernel board.elf -display none -monitor none -serial stdio -nic none "
       "-no-reboot -d exec -dfilter 0x80000000+4 -D entry.trace").split()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verdict(data, trace, rc, late):
    if late:
        return "timeout"
    if rc != 0:
        return "exit"
    entries = re.findall(rb"(?m)^Trace \d+: [^\n]*\[[0-9a-fA-F]+/0*80000000/", trace)
    if not entries:
        return "entry"
    if len(entries) != 1:
        return "duplicate_entry"
    if digest(data) != UART or data != Path(__file__).with_name("expected.uart").read_bytes():
        return "uart"
    return "pass"


def run(image, out):
    data = image.read_bytes()
    if digest(data) != ELF:
        raise SystemExit("unexpected image")
    out.mkdir()
    (out / "board.elf").write_bytes(data)
    buf = bytearray()
    ready = None
    late = False
    with (out / "stderr").open("wb") as err, selectors.DefaultSelector() as sel:
        start = monotonic_ns()
        deadline = start + 10_000_000_000
        with subprocess.Popen(CMD, cwd=out, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=err) as p:
            try:
                sel.register(p.stdout, selectors.EVENT_READ)
                while len(buf) <= 8192:
                    left = (deadline - monotonic_ns()) / 1e9
                    if left <= 0 or not sel.select(left):
                        raise TimeoutError
                    chunk = os.read(p.stdout.fileno(), 4096)
                    if not chunk:
                        p.wait(timeout=max(0, (deadline - monotonic_ns()) / 1e9))
                        break
                    buf.extend(chunk)
                    if ready is None and buf.startswith(b"BOOT\nREADY\n"):
                        ready = monotonic_ns() - start
            except (TimeoutError, subprocess.TimeoutExpired):
                late = True
            finally:
                if p.poll() is None:
                    p.kill()
                p.wait()
    elapsed = monotonic_ns() - start
    late |= elapsed > 10_000_000_000
    (out / "uart").write_bytes(buf)
    path = out / "entry.trace"
    trace = path.read_bytes() if path.exists() else b""
    status = verdict(buf, trace, p.returncode, late)
    record = dict(command=CMD, stdin="DEVNULL", limit_s=10, timeout=late,
                  rc=p.returncode, ready_ns=ready, elapsed_ns=elapsed,
                  rss_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                  elf=digest(data), uart=digest(buf), trace=digest(trace), status=status)
    (out / "result.json").write_text(json.dumps(record, indent=2) + "\n")
    if status != "pass":
        raise SystemExit(status)


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]))
