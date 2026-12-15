"""Compare QEMU dispatch logs with an independent RV64 RAM counter for PR 1."""
from dataclasses import dataclass, replace
from pathlib import Path
import re
from runpy import run_path
import subprocess
import sys


# Only load this lane's existing encoders and checked Lean fixture.
rv = run_path(str(Path(__file__).resolve().parents[1] / "rv64-evaluation.py"))
addi, bne, jump = rv["addi"], rv["bne"], rv["jump"]
require = rv["require"]
BASE = 0x80000000
INPUTS = (-1, 6, 7, 8)
PAYLOAD = bytes(int(x < 7) for x in INPUTS for _ in range(2))
REPEATS = 3
CLOCKS = {
    "normal": ["-accel", "tcg"],
    "single": ["-accel", "tcg,thread=single"],
    "icount": ["-accel", "tcg,thread=single", "-icount", "shift=0,sleep=off"],
}


def fixture(blocks, visits, lead):
    pair, single = blocks
    # x5 points to a dedicated, explicitly zeroed word on the next page.
    code = [0x00001297, 0x0002a303, addi(6, 6, 1), 0x0062a023,
            addi(7, 0, max(1, visits)), bne(6, 7, -20)]
    report = len(code) * 4
    # Independently reload the count, even if the entire entry was skipped.
    code.extend([0x00001297, ((-report & 4095) << 20) | 0x2a303,
                 0x100002b7, 0x00628023])  # UART byte 0
    for x in INPUTS:
        for block in (pair, (single,)):
            code.extend([addi(10, 0, x), addi(11, 0, 100), *block,
                         0x00a28023])  # sb a0,0(x5)
    code.extend([0x001002b7, 0x00005337, 0x55530313, 0x0062a023])  # virt exit
    require(4 * len(code) <= 1024, "code overlaps lead")
    sections = [(0, code), (4096, [0])]
    start = None if visits else report
    if lead:
        # Start at +1024 with no reset shim. Two setup instructions,
        # N iterations of ADDI/BNE, then JAL to the monitored PC.
        start = 1024
        sections.append((start, [0x000082b7, addi(5, 5, lead - 32768),
                                 addi(5, 5, -1), bne(5, 0, -4),
                                 jump(0, -start - 16)]))
    return sections, start


@dataclass(frozen=True)
class Observation:
    uart: bytes
    events: str
    rc: int
    late: bool = False

    def verdict(self):
        if self.late:
            return "timeout"
        if self.rc:
            return "exit"
        if self.uart[1:] != PAYLOAD:
            return "uart"
        if "?" in self.events:
            return "format"
        if not self.uart[0]:
            return "skipped"
        if self.uart[0] > 1:
            return "reentry"
        if self.events != "T":
            return "inconclusive"
        return "pass"


def events(log):
    # Raw host addresses stay in memory. Never cancel a Trace against a
    # stop by arithmetic. A chain may have passed through more than one TB.
    result = []
    for line in log.splitlines():
        if re.fullmatch(rb"Trace 0: 0x[\da-f]+ \[[\da-f]+/0*80000000/[\da-f]+/[\da-f]+\] *", line):
            result.append("T")
        elif re.fullmatch(rb"Stopped execution of TB chain before 0x[\da-f]+ \[0*80000000\] *", line):
            result.append("S")
        elif not re.fullmatch(rb"Linking TBs 0x[\da-f]+ index [01] -> 0x[\da-f]+", line):
            result.append("?")
    return "".join(result)


def boot(sections, start, clock, chain):
    args = ["qemu-system-riscv64", "-machine", "virt", "-smp", "1", "-m", "32M",
            "-bios", "none", "-nodefaults", "-no-user-config", "-display", "none",
            "-monitor", "none", "-serial", "stdio", "-nic", "none", "-no-reboot",
            "-d", "exec" if chain else "exec,nochain", "-dfilter", "0x80000000+4"]
    args += CLOCKS[clock]
    if start is not None:
        args += ["-device", f"loader,addr={BASE + start:#x},cpu-num=0"]
    for offset, words in sections:
        for i, w in enumerate(words):
            addr = BASE + offset + 4 * i
            args += ["-device", f"loader,addr={addr:#x},data={w:#x},data-len=4"]
    try:
        p = subprocess.run(args, stdin=subprocess.DEVNULL, capture_output=True, timeout=5)
    except subprocess.TimeoutExpired:
        return Observation(b"", "", -1, True)
    require(len(p.stderr) <= 8192, "unexpected log size")
    return Observation(p.stdout, events(p.stderr), p.returncode)


def controls(good):
    for change, reason in [
        (dict(late=True), "timeout"), (dict(rc=1), "exit"),
        (dict(uart=good.uart[:-1]), "uart"), (dict(uart=good.uart + b"\0"), "uart"),
        (dict(uart=good.uart[:-1] + b"\x01"), "uart"),
        (dict(events=""), "inconclusive"), (dict(events="TT"), "inconclusive"),
        (dict(events=events(b"Trace 0: truncated")), "format"),
        (dict(uart=b"\x02" + PAYLOAD), "reentry"),
    ]:
        require(replace(good, **change).verdict() == reason, f"missed {reason}")


def main():
    require(len(sys.argv) == 1, "no arguments")
    blocks = rv["kernel"]()
    two_traces = set()
    missed = 0
    print("clock log visits lead events verdict repeats")
    for clock in CLOCKS:
        for chain in (True, False):
            for visits, lead in [(0, 0), (1, 0), (2, 0), (4, 0), (1, 32761), (1, 32765)]:
                image = fixture(blocks, visits, lead)
                boundary = clock == "icount" and lead == 32765
                expected = "TST" if boundary else "T" * (min(2, visits) if chain else visits)
                reason = ("skipped" if not visits else "reentry" if visits > 1 else
                          "inconclusive" if boundary else "pass")
                case = (clock, "exec" if chain else "nochain", visits, lead)
                for _ in range(REPEATS):
                    obs = boot(*image, clock, chain)
                    require(obs.uart == bytes([visits]) + PAYLOAD and not obs.rc and not obs.late,
                            f"boot failed {case} {obs.verdict()}")
                    require((obs.events, obs.verdict()) == (expected, reason),
                            f"unexpected dispatch evidence {case} {obs.events!r} {obs.verdict()}")
                    if obs.events.count("T") == 2:
                        two_traces.add(obs.uart[0])
                    # Compare the PC-presence condition alone, holding the
                    # entire application payload and exit status fixed.
                    if "T" in obs.events and obs.uart[0] > 1:
                        missed += 1
                    if visits == 1 and not lead:
                        controls(obs)
                print(*case, obs.events or "-", obs.verdict(), REPEATS)
    require(two_traces == {1, 2, 4} and missed == len(CLOCKS) * 2 * 2 * REPEATS,
            "missing ambiguity or reentry control")
    print("twoTraceCounts", sorted(two_traces), "presenceMisses", missed)


if __name__ == "__main__":
    main()
