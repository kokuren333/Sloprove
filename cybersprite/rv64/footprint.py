"""Audit a shared COUNT_LT 7 ELF and optional paired monitor observations offline."""

import argparse
import json
import struct
import subprocess
import sys

if __package__:
    from . import compare as rv
else:
    import compare as rv


FORMAT = "rv64-count-lt7-elf-v1"
MAX_ELF = 256 * 1024
MAX_INPUT = 2 * 1024 * 1024
U64 = (1 << 64) - 1
HEADER = struct.Struct("<16sHHIQQQIHHHHHH")
PROGRAM = struct.Struct("<IIQQQQQQ")
IDENT = b"\x7fELF\x02\x01\x01".ljust(16, b"\0")
POLICIES = ("reference", "fixed", "adaptive", "veto")
CHARGES = ("dispatch", "check", "recovery", "reuse", "monitor", "other")


def unsigned(value, name):
    rv.require(rv.integer(value, 0, U64), name)
    return value


def inspect(elf, pair, single, budget, blocks):
    """Measure one contiguous RAM reservation without materializing the image."""
    rv.require(HEADER.size <= len(elf) <= MAX_ELF, "ELF size")
    ident, kind, machine, ver, entry, table, _, flags, size, stride, count, *_ = HEADER.unpack_from(elf)
    rv.require((ident, kind, machine, ver, flags) == (IDENT, 2, 243, 1, 0), "RV64 ELF header")
    rv.require(size == HEADER.size and stride == PROGRAM.size and 1 <= count <= 32
               and table >= size and table % 8 == 0 and table + count * stride <= len(elf),
               "program header table")
    base = end = None
    initialized = zero = writable_zero = 0
    executable = []
    for i in range(count):
        tag, perms, offset, addr, phys, data, memory, align = PROGRAM.unpack_from(elf, table + i * stride)
        # Non-loading metadata only, including GNU_STACK and RISC-V attributes.
        if tag in (0, 4, 6, 0x6474E551, 0x70000003):
            continue
        rv.require(tag == 1 and perms <= 7 and addr == phys, "unsupported segment")
        rv.require(data <= memory and memory > 0 and offset + data <= len(elf)
                   and addr + memory <= 1 << 64, "segment bounds")
        rv.require(align in (0, 1) or (align & (align - 1) == 0 and (addr - offset) % align == 0),
                   "segment alignment")
        rv.require(end is None or addr >= end, "overlapping or unordered loads")
        if base is None:
            base = addr
        end = addr + memory
        initialized += data
        zero += memory - data
        if perms & 2:
            writable_zero += memory - data
        if perms & 1:
            executable.append((addr, addr + data, offset))

    def locate(pc, length):
        rv.require(unsigned(pc, "address") % 4 == 0, "instruction alignment")
        for start, stop, offset in executable:
            if start <= pc and pc + length <= stop:
                return offset + (pc - start)
        raise ValueError("expected file-backed executable range")

    locate(entry, 4)
    offsets = []
    for pc, expected in zip((pair, single), blocks):
        offset = locate(pc, len(expected))
        code = elf[offset:offset + len(expected)]
        rv.decode(code)
        rv.require(code == expected, "different Lean bytes")
        offsets.append(offset)
    span = end - base
    rv.require(span <= unsigned(budget, "RAM budget"), "resident budget")
    return dict(elf_bytes=len(elf), base=base, initialized=initialized, zero_fill=zero,
                writable_zero=writable_zero, gaps=span - initialized - zero, resident=span,
                remaining=budget - span, pair_file=offsets[0], single_file=offsets[1])


def check_run(run, policy, blocks, inputs, monitored, stack, reserved, budget):
    rv.fields(run, "calls stack_used peak_ram instructions")
    calls = run["calls"]
    rv.require(type(calls) is list and 1 <= len(calls) <= rv.MAX_CALLS, "call count")
    rv.require(inputs is None or len(calls) == len(inputs), "stream length")
    slot = None
    body = alerts = vetoes = singles = 0
    for i, row in enumerate(calls):
        slot = rv.check_call(row, i, blocks, policy == "reference", slot)
        if policy == "fixed":
            slot = None  # No selection cache on the static path.
        rv.require(row["in"][2:] == [False, 2, 3], "fresh call contract")
        if inputs is not None:
            rv.expect(row["in"], inputs[i], "different stream")
        alerts += row["commit"][0][1]
        body += sum(done[1] for done in row["done"])
        singles += row["done"][0][1] == 1
        vetoes += row["veto"]
    rv.require(vetoes == int(policy == "veto"), "veto count")
    if policy == "fixed":
        rv.require(singles == len(calls), "fixed compact path")
    if policy in ("adaptive", "veto"):
        rv.require(0 < singles < len(calls), "expected both selections")

    used, peak = run["stack_used"], run["peak_ram"]
    rv.require(used is None or rv.integer(used, 0, stack), "stack high water")
    rv.require(peak is None or rv.integer(peak, reserved, budget), "peak RAM")
    cost = run["instructions"]
    total = None
    if cost is not None:
        rv.fields(cost, "total " + " ".join(CHARGES))
        total = unsigned(cost["total"], "total")
        rv.require(body + sum(unsigned(cost[k], k) for k in CHARGES) == total, "instruction total")
        rv.require(monitored == (cost["monitor"] > 0), "monitor charge")
    return dict(alerts=alerts, body=body, total=total, stack_used=used, peak_ram=peak,
                remaining_at_peak=None if peak is None else budget - peak)


def delta(run, baseline):
    if run["total"] is not None and baseline["total"] is not None:
        return run["total"] - baseline["total"]
    return None


def audit(doc, blocks):
    rv.fields(doc, "format elf pair single budget loads")
    rv.require(doc["format"] == FORMAT, "format")
    raw = doc["elf"]
    rv.require(type(raw) is str and len(raw) <= 2 * MAX_ELF, "ELF hex length")
    elf = bytes.fromhex(raw)
    rv.require(elf.hex() == raw, "ELF hex encoding")
    budget = doc["budget"]
    layout = inspect(elf, doc["pair"], doc["single"], budget, blocks)
    result = dict(layout=layout, loads=None)
    if doc["loads"] is None:
        return result
    rv.fields(doc["loads"], "off on")
    result["loads"] = {}
    inputs = None
    for mode in ("off", "on"):
        load = doc["loads"][mode]
        rv.fields(load, "stack_in_elf stack_extra other_extra runs")
        inside = unsigned(load["stack_in_elf"], "stack in ELF")
        rv.require(inside <= layout["writable_zero"], "embedded stack capacity")
        extra = unsigned(load["stack_extra"], "extra stack")
        reserved = layout["resident"] + extra + unsigned(load["other_extra"], "extra RAM")
        rv.require(reserved <= budget, mode + " reservation exceeds budget")
        rv.fields(load["runs"], " ".join(POLICIES))
        runs = {}
        for policy in POLICIES:
            run = load["runs"][policy]
            try:
                runs[policy] = check_run(run, policy, blocks, inputs, mode == "on",
                                         inside + extra, reserved, budget)
            except ValueError as exc:
                raise ValueError(f"{mode} {policy} {exc}") from exc
            if inputs is None:
                inputs = [row["in"] for row in run["calls"]]
        for policy, run in runs.items():
            run["minus_fixed"] = delta(run, runs["fixed"])
            if mode == "on":
                before = doc["loads"]["off"]["runs"][policy]["calls"]
                after = load["runs"][policy]["calls"]
                rv.require(before == after, policy + " changed with monitor")
                run["minus_off"] = delta(run, result["loads"]["off"]["runs"][policy])
        result["loads"][mode] = dict(calls=len(inputs), stack_reserved=inside + extra,
                                     reserved=reserved, remaining=budget - reserved, runs=runs)
    return result


def sample(blocks):
    """Synthetic observations for arithmetic and parser tests only."""
    start = 0x80000000
    header = HEADER.pack(IDENT, 2, 243, 1, start, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    segment = PROGRAM.pack(1, 5, 120, start, start, 12, 32, 8)
    loads = {}
    for mode, monitor, ram in (("off", 0, 0), ("on", 8, 8)):
        runs = {}
        for policy in POLICIES:
            trace = rv.sample(blocks)
            base, trial = trace["base"]["calls"], trace["trial"]["calls"]
            if policy != "veto":
                trial[-1] = dict(trial[-2], id=7)
            if policy == "fixed":
                for row in trial:
                    row["hit"] = False
            if policy in ("adaptive", "veto"):
                trial[0] = base[0]
            calls = base if policy == "reference" else trial
            cost = dict(dispatch=8, check=0, recovery=0, reuse=0, monitor=monitor, other=32)
            if policy in ("adaptive", "veto"):
                cost.update(check=3, reuse=2, recovery=4 if policy == "veto" else 0)
            cost["total"] = sum(cost.values()) + sum(d[1] for row in calls for d in row["done"])
            runs[policy] = dict(calls=calls, stack_used=None, peak_ram=None, instructions=cost)
        loads[mode] = dict(stack_in_elf=0, stack_extra=16, other_extra=ram, runs=runs)
    return dict(format=FORMAT, elf=(header + segment + b"".join(blocks)).hex(),
                pair=start, single=start + 8, budget=64, loads=loads)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true", help="emit a synthetic input document")
    args = parser.parse_args()
    try:
        if not args.sample:
            raw = sys.stdin.buffer.read(MAX_INPUT + 1)
            rv.require(len(raw) <= MAX_INPUT, "document exceeds 2 MiB")
            doc = json.loads(raw.decode("utf-8"), object_pairs_hook=rv.unique)
        blocks = rv.lean_blocks()
        if args.sample:
            doc = sample(blocks)
        report = audit(doc, blocks)
        print(json.dumps(doc if args.sample else report, separators=(",", ":")))
    except (ValueError, RecursionError, OSError, subprocess.SubprocessError) as exc:
        print(f"RV64 footprint failed: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
