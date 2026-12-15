"""Audit flash and SRAM for an offline RV64 COUNT_LT 7 image and matched runs."""

import argparse
import json
import subprocess
import sys

if __package__:
    from . import compare as rv, footprint as fp
else:
    import compare as rv
    import footprint as fp


FORMAT = "rv64-count-lt7-mcu-v1"


def region(spec):
    rv.fields(spec, "base size budget")
    base, size, budget = (fp.unsigned(spec[k], k) for k in ("base", "size", "budget"))
    rv.require(0 < budget <= size and base + size <= 1 << 64, "region bounds")
    return base, base + size


def disjoint(ranges, name):
    end = 0
    for start, stop in sorted(ranges):
        rv.require(start >= end, name)
        end = stop


def image(doc, blocks):
    flash, flash_end = region(doc["flash"])
    ram, ram_end = region(doc["sram"])
    rv.require(flash_end <= ram or ram_end <= flash, "overlapping regions")
    elf = fp.elf_bytes(doc["elf"])
    segments, offsets = fp.load_segments(elf, doc["pair"], doc["single"], blocks, identity=False)
    stored, files, copies, zeros = [], [], [], []
    xip = initialized = zero = 0
    end = ram
    for perms, offset, addr, phys, data, memory in segments:
        if data:
            rv.require(flash <= phys and phys + data <= flash_end, "outside flash")
            stored.append((phys, phys + data))
            files.append((offset, offset + data))
        if perms in (4, 5):
            rv.require(phys == addr and data == memory, "expected flash identity load")
            xip += data
            continue
        rv.require(perms == 6 and ram <= addr and addr + memory <= ram_end, "expected writable SRAM")
        rv.require(addr % 8 == data % 8 == memory % 8 == 0 and (not data or phys % 8 == 0),
                   "startup alignment")
        end = addr + memory
        if data:
            copies.append([phys, addr, data])
            initialized += data
        if memory > data:
            zeros.append([addr + data, end])
            zero += memory - data

    disjoint(stored, "overlapping flash loads")
    disjoint(files, "overlapping file data")
    rv.require(copies, "missing initialized SRAM")
    # Independent startup map from the linker, in ascending destination order.
    rv.expect(doc["copies"], copies, "copy map")
    rv.expect(doc["zeros"], zeros, "zero map")
    span = max(stop for _, stop in stored) - flash
    layout = dict(elf_bytes=len(elf), pair_file=offsets[0], single_file=offsets[1],
                  flash_resident=xip, initialized=initialized, zero_fill=zero,
                  flash_gaps=span - xip - initialized, flash_reserved=span,
                  flash_remaining=doc["flash"]["budget"] - span)
    writable = dict(base=ram, resident=end - ram, writable_ranges=zeros, writable_zero=zero)
    return layout, writable


def memory(doc, blocks, labels=("reuse",)):
    """Charge each named allocation once, including its internal padding."""
    layout, writable = image(doc, blocks)
    rv.fields(doc["loads"], "off on")
    rv.require(type(doc["other"]) is list and len(doc["other"]) <= 63 - len(labels),
               "other reservations")
    common = [doc[k] for k in labels] + doc["other"]
    capacity, budget = doc["sram"]["size"], doc["sram"]["budget"]
    reservations = {}
    for mode in ("off", "on"):
        load = doc["loads"][mode]
        rv.fields(load, "monitor runs")
        monitor = load["monitor"]
        rv.require((monitor is None) == (mode == "off"), "monitor reservation")
        ranges = common if monitor is None else [*common, monitor]
        stack, reserved = fp.stack_layout(doc["stacks"], ranges, writable, capacity)
        # stack_layout partitions the entire zero-fill tail among these labels.
        # Never add zero-fill a second time or subtract unused stack headroom.
        allocated = {k: doc[k][1] - doc[k][0] for k in labels}
        extra = 0 if monitor is None else monitor[1] - monitor[0]
        other = sum(b - a for a, b in doc["other"])
        gaps = reserved - layout["initialized"] - stack - sum(allocated.values()) - extra - other
        reservations[mode] = dict(stack_reserved=stack, **allocated, monitor=extra, other=other,
                                  gaps=gaps, reserved=reserved, remaining=budget - reserved)
    return layout, reservations


def admission(layout, loads, budget):
    for load in loads.values():
        fits = layout["flash_remaining"] >= 0 and load["remaining"] >= 0
        for run in load["runs"].values():
            if run["peak_ram"] is not None:
                run["remaining_at_peak"] = budget - run["peak_ram"]
                fits = fits and run["remaining_at_peak"] >= 0
        load["fits"] = fits
    return dict(layout=layout, loads=loads)


def audit(doc, blocks):
    rv.fields(doc, "format unit elf pair single flash sram copies zeros stacks reuse other loads")
    rv.require(doc["format"] == FORMAT and doc["unit"] == "bytes", "MCU format or unit")
    layout, reservations = memory(doc, blocks)
    loads = fp.compare_runs(doc["loads"], reservations, blocks, doc["sram"]["size"],
                            doc["stacks"], mcu_profile=True)
    return admission(layout, loads, doc["sram"]["budget"])


def sample(blocks):
    """Synthetic flash code, copied data, zeroed state and one external stack."""
    flash, ram = 0x20000000, 0x80000000
    header = fp.HEADER.pack(fp.IDENT, 2, 243, 1, flash, 64, 0, 0, 64, 56, 2, 0, 0, 0)
    code = fp.PROGRAM.pack(1, 5, 176, flash, flash, 128, 128, 8)
    data = fp.PROGRAM.pack(1, 6, 304, ram, flash + 128, 16, 48, 8)
    elf = header + code + data + b"".join(blocks).ljust(128, b"\0") + bytes(range(16))
    start, top = ram + 48, ram + 304
    before = "a5" * 16 + "aa" * 240
    depths = dict(reference=64, fixed=64, adaptive=96, veto=128)
    loads = fp.sample(blocks)["loads"]
    for mode, load in loads.items():
        runs = load["runs"]
        loads[mode] = dict(monitor=None if mode == "off" else [top, top + 32], runs=runs)
        for policy, run in runs.items():
            del run["stack_used"]
            depth = depths[policy] + (16 if mode == "on" else 0)
            after = before[:-2 * depth] + "00" * depth
            run["snapshots"] = [dict(start=start, before=before, after=after, min_sp=top - depth)]
            run["arrivals"] = [4, 0, 0, 0, 1, 2, 0, 1]
            cost = run["instructions"]
            cost["startup"] = 12
            cost["total"] += cost["startup"]
    return dict(format=FORMAT, unit="bytes", elf=elf.hex(), pair=flash, single=flash + 8,
                flash=dict(base=flash, size=256, budget=144),
                sram=dict(base=ram, size=512, budget=336),
                copies=[[flash + 128, ram, 16]], zeros=[[ram + 16, ram + 48]],
                stacks=[dict(start=start, low=start + 16, top=top, end=top)],
                reuse=[ram + 16, ram + 32], other=[[ram + 32, ram + 48]], loads=loads)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true", help="emit a synthetic input document")
    args = parser.parse_args()
    try:
        doc = None if args.sample else fp.read_input()
        blocks = rv.lean_blocks()
        if args.sample:
            doc = sample(blocks)
        report = audit(doc, blocks)
        print(json.dumps(doc if args.sample else report, separators=(",", ":")))
        return 0 if all(load["fits"] for load in report["loads"].values()) else 1
    except (ValueError, RecursionError, OSError, subprocess.SubprocessError) as exc:
        print(f"RV64 MCU audit failed: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
