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
STACK_FORMAT = "rv64-count-lt7-stack-v1"
MAX_STACK_BYTES = 16 * 1024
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


def elf_bytes(raw):
    rv.require(type(raw) is str and len(raw) <= 2 * MAX_ELF, "ELF hex length")
    elf = bytes.fromhex(raw)
    rv.require(elf.hex() == raw, "ELF hex encoding")
    return elf


def load_segments(elf, pair, single, blocks, *, identity=True):
    """Check the shared ELF structure and locate both emitted blocks by VMA."""
    rv.require(HEADER.size <= len(elf) <= MAX_ELF, "ELF size")
    ident, kind, machine, ver, entry, table, _, flags, size, stride, count, *_ = HEADER.unpack_from(elf)
    rv.require((ident, kind, machine, ver, flags) == (IDENT, 2, 243, 1, 0), "RV64 ELF header")
    rv.require(size == HEADER.size and stride == PROGRAM.size and 1 <= count <= 32
               and table >= size and table % 8 == 0 and table + count * stride <= len(elf),
               "program header table")
    end = 0
    segments = []
    executable = []
    for i in range(count):
        tag, perms, offset, addr, phys, data, memory, align = PROGRAM.unpack_from(elf, table + i * stride)
        # Non-loading metadata only, including GNU_STACK and RISC-V attributes.
        if tag in (0, 4, 6, 0x6474E551, 0x70000003):
            continue
        rv.require(tag == 1 and perms <= 7 and (not identity or addr == phys), "unsupported segment")
        rv.require(data <= memory and memory > 0 and offset + data <= len(elf)
                   and addr + memory <= 1 << 64, "segment bounds")
        rv.require(align in (0, 1) or (align & (align - 1) == 0 and (addr - offset) % align == 0),
                   "segment alignment")
        rv.require(addr >= end, "overlapping or unordered loads")
        end = addr + memory
        segments.append((perms, offset, addr, phys, data, memory))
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
    return segments, offsets


def inspect(elf, pair, single, budget, blocks, *, with_ranges=False):
    """Measure one contiguous RAM reservation without materializing the image."""
    segments, offsets = load_segments(elf, pair, single, blocks)
    base = segments[0][2]
    initialized = zero = 0
    writable = []
    for perms, _, addr, _, data, memory in segments:
        end = addr + memory
        initialized += data
        zero += memory - data
        if perms & 2 and memory > data:
            writable.append([addr + data, end])
    span = end - base
    rv.require(span <= unsigned(budget, "RAM budget"), "resident budget")
    layout = dict(elf_bytes=len(elf), base=base, initialized=initialized, zero_fill=zero,
                  writable_zero=sum(b - a for a, b in writable),
                  gaps=span - initialized - zero, resident=span,
                  remaining=budget - span, pair_file=offsets[0], single_file=offsets[1])
    if with_ranges:
        layout["writable_ranges"] = writable
    return layout


def stack_layout(stacks, other, layout, budget):
    """Check map intervals and charge the entire occupied span, including holes."""
    rv.require(type(stacks) is list and 1 <= len(stacks) <= 8, "stack count")
    rv.require(type(other) is list and len(other) <= 64, "other reservations")
    base = layout["base"]
    end = base + layout["resident"]
    rv.require(base + budget <= 1 << 64, "RAM address overflow")
    ranges = []
    physical = 0
    for stack in stacks:
        rv.fields(stack, "start low top end")
        start, low, top, stop = (unsigned(stack[k], "stack address")
                                 for k in ("start", "low", "top", "end"))
        rv.require(start + 4 <= low < top <= stop and top % 16 == 0, "stack geometry")
        physical += stop - start
        ranges.append((start, stop))
    rv.require(physical <= MAX_STACK_BYTES, "stack byte limit")
    for interval in other:
        rv.require(type(interval) is list and len(interval) == 2, "reservation interval")
        ranges.append(tuple(unsigned(x, "reservation address") for x in interval))
    cursor = base
    inside = 0
    for a, b in sorted(ranges):
        rv.require(base <= a < b <= base + budget, "reservation outside RAM budget")
        rv.require(cursor <= a, "overlapping reservations")
        if a < end:
            rv.require(any(lo <= a and b <= hi for lo, hi in layout["writable_ranges"]),
                       "expected one writable zero-fill range")
            inside += b - a
        cursor = b
    rv.require(inside == layout["writable_zero"], "incomplete writable zero-fill map")
    return physical, max(cursor, end) - base


def stack_observation(stack, snapshot):
    rv.fields(snapshot, "start before after min_sp")
    start, low, top = stack["start"], stack["low"], stack["top"]
    rv.expect(snapshot["start"], start, "snapshot address")
    guard, size = low - start, top - low

    def buffer(key):
        raw = snapshot[key]
        rv.require(type(raw) is str and len(raw) == 2 * (top - start), "snapshot byte length")
        data = bytes.fromhex(raw)
        rv.require(data.hex() == raw, "snapshot hex encoding")
        rv.require(data[:guard] == b"\xa5" * guard, "stack guard")
        return data[guard:]

    rv.require(buffer("before") == b"\xaa" * size, "initial stack fill")
    # For a descending stack, one changed byte at the low end spans the whole buffer.
    depth = len(buffer("after").lstrip(b"\xaa"))
    sp = snapshot["min_sp"]
    if sp is not None:
        rv.require(rv.integer(sp, low, top) and sp % 16 == 0, "stack pointer")
    pointer = None if sp is None else top - sp
    observed = max(depth, pointer or 0)
    return dict(start=start, reserved=stack["end"] - start, guard=guard, usable=size,
                unchanged_prefix=size - depth, fill_depth=depth, sp_depth=pointer,
                sp_minus_fill=None if pointer is None else pointer - depth,
                observed=observed, remaining_usable=size - observed)


def queue_peak(arrivals, count):
    """Reconstruct backlog before each removal, with one removal per committed call."""
    rv.require(type(arrivals) is list and len(arrivals) == count, "arrival count")
    pending = peak = 0
    for n in arrivals:
        rv.require(rv.integer(n, 0, count), "arrival size")
        pending += n
        rv.require(pending > 0, "empty queue")
        peak = max(peak, pending)
        pending -= 1
    rv.require(pending == 0, "unfinished work")
    return peak


def check_run(run, policy, blocks, inputs, monitored, stack_bytes, reserved, budget, stacks=None,
              *, mcu_profile=False):
    evidence = "stack_used" if stacks is None else "arrivals snapshots"
    rv.fields(run, "calls peak_ram instructions " + evidence)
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

    peak = run["peak_ram"]
    rv.require(peak is None or rv.integer(peak, reserved, budget), "peak RAM")
    cost = run["instructions"]
    total = None
    if cost is not None:
        charges = CHARGES + ("startup",) if mcu_profile else CHARGES
        rv.fields(cost, "total " + " ".join(charges))
        total = unsigned(cost["total"], "total")
        rv.require(body + sum(unsigned(cost[k], k) for k in charges) == total, "instruction total")
        rv.require(monitored == (cost["monitor"] > 0), "monitor charge")
        if mcu_profile:
            rv.require(cost["startup"] > 0, "startup charge")
    result = dict(alerts=alerts, body=body, total=total, peak_ram=peak,
                  remaining_at_peak=None if peak is None else budget - peak)
    if stacks is None:
        used = run["stack_used"]
        rv.require(used is None or rv.integer(used, 0, stack_bytes), "stack high water")
        result["stack_used"] = used
    else:
        rv.require(mcu_profile or cost is not None, "missing instruction costs")
        snapshots = run["snapshots"]
        rv.require(type(snapshots) is list and len(snapshots) == len(stacks), "snapshot count")
        result["stacks"] = [stack_observation(s, obs) for s, obs in zip(stacks, snapshots)]
        result["queue_peak"] = queue_peak(run["arrivals"], len(calls))
        result["monitor"] = None if cost is None else cost["monitor"]
        if mcu_profile:
            result["startup"] = None if cost is None else cost["startup"]
    return result


def delta(run, baseline):
    if run["total"] is not None and baseline["total"] is not None:
        return run["total"] - baseline["total"]
    return None


def audit(doc, blocks):
    rv.require(type(doc) is dict and doc.get("format") in (FORMAT, STACK_FORMAT), "format")
    detailed = doc["format"] == STACK_FORMAT
    rv.fields(doc, "format elf pair single budget loads" + (" unit stacks" if detailed else ""))
    if detailed:
        rv.require(doc["unit"] == "bytes", "stack unit")
    elf = elf_bytes(doc["elf"])
    budget = doc["budget"]
    layout = inspect(elf, doc["pair"], doc["single"], budget, blocks, with_ranges=detailed)
    result = dict(layout=layout, loads=None)
    if not detailed and doc["loads"] is None:
        return result
    rv.fields(doc["loads"], "off on")
    reservations = {}
    for mode in ("off", "on"):
        load = doc["loads"][mode]
        if detailed:
            rv.fields(load, "other runs")
            stack, reserved = stack_layout(doc["stacks"], load["other"], layout, budget)
        else:
            rv.fields(load, "stack_in_elf stack_extra other_extra runs")
            inside = unsigned(load["stack_in_elf"], "stack in ELF")
            rv.require(inside <= layout["writable_zero"], "embedded stack capacity")
            extra = unsigned(load["stack_extra"], "extra stack")
            stack = inside + extra
            reserved = layout["resident"] + extra + unsigned(load["other_extra"], "extra RAM")
            rv.require(reserved <= budget, mode + " reservation exceeds budget")
        reservations[mode] = dict(stack_reserved=stack, reserved=reserved, remaining=budget - reserved)
    result["loads"] = compare_runs(doc["loads"], reservations, blocks, budget, doc.get("stacks"))
    return result


def compare_runs(loads, reservations, blocks, budget, stacks, *, mcu_profile=False):
    """Match all eight runs, after each profile has checked its own memory map."""
    result = {}
    inputs = arrivals = None
    for mode in ("off", "on"):
        load, memory = loads[mode], reservations[mode]
        rv.fields(load["runs"], " ".join(POLICIES))
        runs = {}
        for policy in POLICIES:
            run = load["runs"][policy]
            try:
                runs[policy] = check_run(run, policy, blocks, inputs, mode == "on",
                                         memory["stack_reserved"], memory["reserved"], budget,
                                         stacks, mcu_profile=mcu_profile)
                if stacks is not None:
                    if arrivals is None:
                        arrivals = run["arrivals"]
                    rv.expect(run["arrivals"], arrivals, "different arrivals")
            except ValueError as exc:
                raise ValueError(f"{mode} {policy} {exc}") from exc
            if inputs is None:
                inputs = [row["in"] for row in run["calls"]]
        for policy, run in runs.items():
            run["minus_fixed"] = delta(run, runs["fixed"])
            if mode == "on":
                before = loads["off"]["runs"][policy]["calls"]
                after = load["runs"][policy]["calls"]
                rv.require(before == after, policy + " changed with monitor")
                off = result["off"]["runs"][policy]
                run["minus_off"] = delta(run, off)
            if stacks is not None:
                for i, obs in enumerate(run["stacks"]):
                    obs["minus_fixed"] = obs["observed"] - runs["fixed"]["stacks"][i]["observed"]
                    if mode == "on":
                        obs["minus_off"] = obs["observed"] - off["stacks"][i]["observed"]
        result[mode] = dict(memory, calls=len(inputs), runs=runs)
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


def stack_sample(blocks):
    """Synthetic changing arrivals with one shared downward-growing stack."""
    doc = sample(blocks)
    base = doc["pair"]
    start = base + 32
    low = start + 16
    top = low + 4096
    header = HEADER.pack(IDENT, 2, 243, 1, base, 64, 0, 0, 64, 56, 2, 0, 0, 0)
    code = PROGRAM.pack(1, 5, 176, base, base, 12, 12, 8)
    data = PROGRAM.pack(1, 6, 188, base + 16, base + 16, 0, top - (base + 16), 4)
    doc.update(format=STACK_FORMAT, unit="bytes", budget=4224,
               elf=(header + code + data + b"".join(blocks)).hex(),
               stacks=[dict(start=start, low=low, top=top, end=top)])
    before = "a5" * 16 + "aa" * 4096
    depths = dict(reference=640, fixed=768, adaptive=768, veto=1152)
    for mode, load in doc["loads"].items():
        runs = load["runs"]
        other = [[base + 16, start]]
        if mode == "on":
            other.append([top + 16, top + 48])
        doc["loads"][mode] = dict(other=other, runs=runs)
        for policy, run in runs.items():
            depth = depths[policy] + (32 if mode == "on" else 0)
            sp = top - depth - (256 if policy == "adaptive" else 0)
            after = before[:-2 * depth] + "00" * depth
            del run["stack_used"]
            run["snapshots"] = [dict(start=start, before=before, after=after, min_sp=sp)]
            run["arrivals"] = [4, 0, 0, 0, 1, 2, 0, 1]
    return doc


def read_input():
    raw = sys.stdin.buffer.read(MAX_INPUT + 1)
    rv.require(len(raw) <= MAX_INPUT, "document exceeds 2 MiB")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=rv.unique)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    examples = parser.add_mutually_exclusive_group()
    examples.add_argument("--sample", dest="example", action="store_const", const=sample,
                          help="emit a synthetic input document")
    examples.add_argument("--stack-sample", dest="example", action="store_const", const=stack_sample,
                          help="emit synthetic stack evidence and changing arrivals")
    args = parser.parse_args()
    try:
        if not args.example:
            doc = read_input()
        blocks = rv.lean_blocks()
        if args.example:
            doc = args.example(blocks)
        report = audit(doc, blocks)
        print(json.dumps(doc if args.example else report, separators=(",", ":")))
    except (ValueError, RecursionError, OSError, subprocess.SubprocessError) as exc:
        print(f"RV64 footprint failed: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
