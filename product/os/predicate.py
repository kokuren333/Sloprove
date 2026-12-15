"""One local p1 source form for a pure AxiomLang predicate."""

import re
from dataclasses import dataclass

import schedule

MAX_BYTES = 18  # p1:00000001:x<-64 plus optional LF


@dataclass(frozen=True)
class Offer(schedule.Extension):
    source: str


def requirement(generation, cut, samples):
    # One fresh call per dispatch. Source cannot set scheduling parameters.
    return schedule.Intent(generation, cut, samples, 1, 1, "0" * len(samples))


def proposal(pin, stdin):
    data = bytearray()
    try:
        while len(data) <= MAX_BYTES:
            chunk = stdin.read(MAX_BYTES + 1 - len(data))
            if chunk is None:
                raise ValueError("proposal_io")
            if not chunk:
                break
            data.extend(chunk)
    except OSError:
        raise ValueError("proposal_io") from None
    if len(data) > MAX_BYTES:
        raise ValueError("proposal_too_large")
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


def review(pin, candidate, blocks):
    """Bind the canonical Lean round trip and both traces to this invocation."""
    cut = pin.threshold
    source = candidate.source if candidate else f"p1:{pin.generation}:x<{cut}"
    offered_cut = candidate.threshold if candidate else cut
    # Reconstruct little-endian words independently from the requirement.
    imm = (cut & 0xfff) << 20
    original = dict(hex=(imm | 0x593).to_bytes(4, "little").hex() + "3325b500", fuel=2)
    compact = dict(hex=(imm | 0x52513).to_bytes(4, "little").hex(), fuel=1)
    expected = [int(x < cut) for x in pin.samples]
    if (pin != requirement(pin.generation, cut, pin.samples)
            or (candidate is not None and candidate.batch != 1)
            or source != f"p1:{pin.generation}:x<{offered_cut}"
            or blocks != dict(source=source, vm_bits=32 + abs(cut), matched=offered_cut == cut,
                              original=original, compact=compact,
                              pair_bits=expected, compact_bits=expected)):
        raise ValueError("inconsistent_reference")
    witness = None
    if offered_cut != cut:
        x = min(cut, offered_cut)
        witness = dict(x=x, intent=x < cut, proposed=x < offered_cut)
    return dict(version="p1", generation=pin.generation, app="COUNT_LT",
                input="x : Int (signed i32)", slot=0, allowed_effects=[],
                intent=expression(cut), decoded=expression(offered_cut) if candidate else None,
                source=source if candidate else None, counterexample=witness,
                eligible=candidate is not None and blocks["matched"],
                policy=dict(version="os1", batch=1, scratch="dead", fresh=True),
                vm_bits=blocks["vm_bits"], original=original, compact=compact)
