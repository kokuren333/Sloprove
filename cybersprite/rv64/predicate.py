"""Replay one local, typed COUNT_LT 7 proposal against an owned MCU fixture."""

import json
import re
import subprocess
import sys
from typing import NamedTuple

if __package__:
    from . import compare as rv, footprint as fp, mcu
else:
    import compare as rv
    import footprint as fp
    import mcu


POLICY = "rv64-count-lt7-predicate-v1"
MAX_BYTES = 26
INTENT = b"v1 i32->bool x<7"
# Local stored image, independent of proposal elaboration and emission.
STORED = (bytes.fromhex("930570003325b500"), bytes.fromhex("13257500"))
STREAM = (*rv.INPUTS, 2147483647, 2147483647)
SRAM = 320


class Checked(NamedTuple):
    source: bytes
    policy: str
    blocks: tuple
    image: bytes


def check(raw):
    rv.require(type(raw) is bytes and len(raw) <= MAX_BYTES, "predicate size")
    rv.require(re.fullmatch(rb"v1 i32->bool x<(?:0|-?[1-9][0-9]{0,9})", raw),
               "predicate format")
    # Keep the cutoff variable through infer and the erased-term comparison.
    blocks = rv.lean_blocks(predicate=raw.decode("ascii"))
    rv.require(raw == INTENT and blocks == STORED, "independent intent or emission")
    return Checked(raw, POLICY, blocks, bytes.fromhex(mcu.sample(STORED)["elf"]))


def simulate(policy, blocks, calls):
    """Keep the count and the proposed selection private for the entire stream."""
    rv.require(policy in fp.POLICIES, "unknown policy")
    pair, single = blocks
    fixed = policy == "fixed"
    trial = policy in ("adaptive", "veto")
    previous = single if fixed else pair
    selected = previous
    slot = None
    count = body = hits = 0
    discarded = []
    rv.require(len(calls) == len(STREAM), "stream length")
    for i, (x, row) in enumerate(zip(STREAM, calls)):
        # One reference call before staging. Reuse only the decision on exact repeats.
        hit = slot is not None and slot[0] == x
        code = slot[1] if hit else (single if trial and i > 0 else previous)
        hits += hit
        done = [rv.completion(code, x, 100)]
        bit = done[0][2]
        if policy == "veto" and i == len(STREAM) - 1:
            bit ^= 1  # Fault in private state after fallthrough.
        veto = bit != int(x < 7)
        if veto:
            rv.require(trial and code == single and not discarded, "unexpected mismatch")
            discarded.append([i, bit])
            done.append(rv.completion(previous, x, 100))
            bit = done[-1][2]
        rv.require(bit == int(x < 7), "failed reference retry")
        slot = (x, code) if trial and code == single and not veto else None
        body += sum(block[1] for block in done)
        # Compare against the separately audited MCU trace, including the producer.
        rv.expect([row["id"], row["in"], row["hit"], row["veto"], row["done"], row["commit"]],
                  [i, [x, 100, False, 2, 3], hit, veto, done, [[done[-1][0], bit, done[-1][3]]]],
                  "replay trace")
        count += bit

    rv.require(count == sum(x < 7 for x in STREAM), "alert count")
    if trial and not discarded:
        selected = single
    return dict(previous=previous.hex(), selected=selected.hex(), published=[count],
                discarded=discarded, hits=hits, body=body)


def replay(checked, *, live=False, fuel=2, reserve=3):
    """Recheck the immutable snapshot against the current fixture at fresh entry."""
    rv.require(checked.source == INTENT and checked.policy == POLICY, "stale binding")
    rv.expect([live, fuel, reserve], [False, 2, 3], "fresh call contract")
    doc = mcu.sample(STORED)
    doc["sram"]["budget"] = SRAM
    rv.expect(checked.image, bytes.fromhex(doc["elf"]), "changed image")
    rv.require(checked.blocks == STORED, "changed blocks")
    # Audit both sets of fixture observations. Only simulate admitted loads.
    audit = mcu.audit(doc, checked.blocks)
    layout = audit["layout"]
    a, b = layout["pair_file"], layout["single_file"]
    blocks = (checked.image[a:a + 8], checked.image[b:b + 4])
    loads = {}
    for mode, load in audit["loads"].items():
        runs = {}
        loads[mode] = dict(reserved=load["reserved"], remaining=load["remaining"],
                           peak_ram=None, fits=load["fits"], runs=runs)
        if not load["fits"]:
            continue
        for name in fp.POLICIES:
            fixture = doc["loads"][mode]["runs"][name]
            result = simulate(name, blocks, fixture["calls"])
            audited = load["runs"][name]
            rv.expect(result["body"], audited["body"], "block instructions")
            runs[name] = dict(result, assigned=fixture["instructions"],
                              minus_fixed=audited["minus_fixed"])
    return dict(policy=POLICY, source=checked.source.decode("ascii"), stream=STREAM,
                blocks=[b.hex() for b in blocks], layout=layout, loads=loads,
                limits=dict(source_bytes=MAX_BYTES, predicate_nodes=3, depth=2, vm_bits=39,
                            vm_slots=3, vm_fuel=6, source_fuel=fuel, attempt_reserve=reserve,
                            lean_seconds=30, flash_bytes=doc["flash"]["budget"], sram_bytes=SRAM),
                proved_ram_bound=None, measured_total=None)


def main():
    try:
        rv.require(len(sys.argv) == 1, "expected one predicate on stdin")
        checked = check(sys.stdin.buffer.read(MAX_BYTES + 1))
        print(json.dumps(replay(checked), separators=(",", ":")))
    except subprocess.SubprocessError:
        print("predicate refused: Lean check failed or timed out", file=sys.stderr)
        return 2
    except (ValueError, OSError) as exc:
        print(f"predicate refused: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
