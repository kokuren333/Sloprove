"""One local p1 source form for a pure AxiomLang predicate."""

import os
import re
import select
from dataclasses import dataclass
from io import BytesIO
from time import monotonic_ns

import roll
import schedule

MAX_BYTES = 18  # p1:00000001:x<-64 plus optional LF
INTAKE_MS = 1000
NS_PER_MS = 1_000_000


@dataclass(frozen=True)
class Offer(schedule.Extension):
    source: str


def requirement(generation, cut, samples):
    # One fresh call per dispatch. Source cannot set scheduling parameters.
    return schedule.Intent(generation, cut, samples, 1, 1, "0" * len(samples))


def _record(stdin):
    """Read a fresh, exclusive stdin descriptor or an in-memory fixture."""
    deadline = monotonic_ns() + INTAKE_MS * NS_PER_MS
    data = bytearray()
    fd = None
    if not isinstance(stdin, BytesIO):
        if not hasattr(select, "poll"):
            raise ValueError("proposal_io")
        fd = stdin.fileno()
        poller = select.poll()
        poller.register(fd, select.POLLIN)
        blocking = os.get_blocking(fd)
        if blocking:
            os.set_blocking(fd, False)
    try:
        while len(data) <= MAX_BYTES:
            size = MAX_BYTES + 1 - len(data)
            if fd is None:
                chunk = stdin.read(size)
            else:
                remaining = deadline - monotonic_ns()
                if remaining <= 0:
                    raise ValueError("proposal_timeout")
                events = poller.poll((remaining + NS_PER_MS - 1) // NS_PER_MS)
                if not events or monotonic_ns() >= deadline:
                    raise ValueError("proposal_timeout")
                if events[0][1] & (select.POLLERR | select.POLLNVAL):
                    raise ValueError("proposal_io")
                # A hangup can still have queued bytes. Only a zero read ends the record.
                try:
                    chunk = os.read(fd, size)
                except BlockingIOError:
                    continue
            if monotonic_ns() >= deadline:
                raise ValueError("proposal_timeout")
            if chunk is None:
                raise ValueError("proposal_io")
            if not chunk:
                return data
            data.extend(chunk)
        raise ValueError("proposal_too_large")
    finally:
        if fd is not None and blocking:
            os.set_blocking(fd, True)


def proposal(pin, stdin):
    try:
        data = _record(stdin)
    except OSError:
        raise ValueError("proposal_io") from None
    match = re.fullmatch(rb"(p1:([0-9a-f]{8}):x<(0|-?[1-9][0-9]?))\n?", data)
    if not match:
        raise ValueError("malformed_proposal")
    source, generation, literal = match.groups()
    if generation.decode() != pin.generation:
        raise ValueError("stale_generation")
    cut = int(literal)
    if not -64 <= cut <= 63:
        raise ValueError("unsupported_threshold")
    return Offer(cut, 1, source.decode())


def expression(cut):
    return dict(predicate=f"x < {cut}", result="Bool",
                mask=f"if x < {cut} then 1 else 0", mask_result="Int")


def exact(actual, expected):
    """Compare against a fixed p1 structure without numeric coercion."""
    if type(actual) is not type(expected):
        return False
    if type(expected) is dict:
        return len(actual) == len(expected) and all(
            type(key) is str and key in expected and exact(value, expected[key])
            for key, value in actual.items())
    if type(expected) is list:
        return len(actual) == len(expected) and all(
            exact(a, b) for a, b in zip(actual, expected))
    return actual == expected


def review(pin, candidate, blocks):
    """Bind the canonical Lean round trip and both traces to this invocation."""
    cut = pin.threshold
    source = candidate.source if candidate else f"p1:{pin.generation}:x<{cut}"
    offered_cut = candidate.threshold if candidate else cut
    # Reconstruct little-endian words independently from the requirement.
    imm = (cut & 0xfff) << 20
    original = dict(hex=(imm | 0x593).to_bytes(4, "little").hex() + "3325b500", fuel=2)
    compact = dict(hex=(imm | 0x52513).to_bytes(4, "little").hex(), fuel=1)
    bits = [int(x < cut) for x in pin.samples]
    expected = dict(source=source, vm_bits=32 + abs(cut), matched=offered_cut == cut,
                    original=original, compact=compact, pair_bits=bits, compact_bits=bits)
    eligible = candidate is not None and expected["matched"]
    policy = dict(version="os1", scratch="dead", fresh=True)
    if isinstance(pin, roll.PredicateIntent):
        starts = ",".join(map(str, pin.starts))
        required = roll.requirement(pin.generation, cut, pin.samples, starts)
        expected["counts"] = [sum(bits[i:i + roll.WIDTH])
                              for i in range(len(bits) - roll.WIDTH + 1)]
        policy.update(mode="ROLL" if eligible else "DIRECT", width=roll.WIDTH,
                      starts=list(pin.starts), max_reuse_stride=roll.MAX_STRIDE if eligible else 0,
                      controls=[list(action) for action in required.controls] if eligible else [])
    else:
        required = requirement(pin.generation, cut, pin.samples)
        policy.update(batch=1)
    if (pin != required
            or (candidate is not None and candidate.batch != 1)
            or source != f"p1:{pin.generation}:x<{offered_cut}"
            or not exact(blocks, expected)):
        raise ValueError("inconsistent_reference")
    witness = None
    if offered_cut != cut:
        x = min(cut, offered_cut)
        witness = dict(x=x, intent=x < cut, proposed=x < offered_cut)
    return dict(version="p1", generation=pin.generation, app="COUNT_LT",
                input="x : Int (signed i32)", slot=0, allowed_effects=[],
                intent=expression(cut), decoded=expression(offered_cut) if candidate else None,
                source=source if candidate else None, counterexample=witness,
                eligible=eligible, policy=policy,
                vm_bits=blocks["vm_bits"], original=original, compact=compact)
