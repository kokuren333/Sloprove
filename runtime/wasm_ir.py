"""Inspect or round-trip a bounded Wasm module. Optionally check and elide its final zero write."""
import argparse
from dataclasses import dataclass, field
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import subprocess
import sys

MAGIC = b"\0asm\1\0\0\0"
LIMITS = dict(input_bytes=65536, sections=32, vector_items=256, segments=64,
              name_bytes=256, leb_bytes=5, validation_seconds=5, frame_seconds=15)
ORDER = (1, 2, 3, 5, 6, 7, 12, 10, 11)
ROOT = Path(__file__).resolve().parents[1]


class Refused(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Refused(reason)


def digest(data):
    return sha256(data).hexdigest()


def encode(n, threshold=128):
    """Canonical u32, or nonnegative i32 with threshold 64."""
    out = bytearray()
    while n >= threshold:
        out.append(128 | (n & 127))
        n >>= 7
    out.append(n)
    return bytes(out)


class Reader:
    def __init__(self, data, start=0, end=None):
        self.data = data
        self.pos = start
        self.end = len(data) if end is None else end

    def take(self, size):
        start = self.pos
        require(size <= self.end - start, "truncated")
        self.pos += size
        return self.data[start:self.pos]

    def byte(self):
        return self.take(1)[0]

    def number(self, signed=False):
        value = 0
        for shift in range(0, 35, 7):
            b = self.byte()
            value |= (b & 127) << shift
            if b < 128:
                if signed and b & 64:
                    value -= 1 << (shift + 7)
                low = -(1 << 31) if signed else 0
                require(low <= value < low + (1 << 32), "leb_overflow")
                return value
        raise Refused("leb_too_long")

    def count(self, limit=LIMITS["vector_items"]):
        n = self.number()
        require(n <= limit, "vector_limit")
        return n

    def name(self):
        try:
            return self.take(self.count(LIMITS["name_bytes"])).decode("utf-8")
        except UnicodeDecodeError:
            raise Refused("invalid_name") from None

    def const(self):
        require(self.byte() == 0x41, "expected_i32_const")
        value = self.number(signed=True)
        require(self.byte() == 11, "unsupported_expression")
        return value


@dataclass(frozen=True)
class Section:
    kind: int
    start: int
    header: bytes
    payload: bytes
    name: str | None = None

    @property
    def body(self):
        return self.start + len(self.header)

    @property
    def end(self):
        return self.body + len(self.payload)


@dataclass(frozen=True)
class Segment:
    start: int
    header: bytes
    offset: int
    data: bytes

    @property
    def body(self):
        return self.start + len(self.header)

    @property
    def stop(self):
        return self.offset + len(self.data)


@dataclass
class Module:
    sections: list[Section] = field(default_factory=list)
    imports: list[dict] = field(default_factory=list)
    exports: list[dict] = field(default_factory=list)
    memory: dict | None = None
    bodies: list[tuple[int, int]] = field(default_factory=list)
    segments: list[Segment] = field(default_factory=list)
    count_bytes: bytes = b""

    def _emit(self, cut=False):
        """Keep original encodings, including padding, except the two counts on a cut."""
        out = bytearray(MAGIC)
        for s in self.sections:
            if s.kind != 11:
                out.extend(s.header + s.payload)
                continue
            kept = self.segments[:-1] if cut else self.segments
            count = encode(len(kept)) if cut else self.count_bytes
            payload = count + b"".join(w.header + w.data for w in kept)
            out.extend(b"\x0b" + encode(len(payload)) if cut else s.header)
            out.extend(payload)
        return bytes(out)

    def round_trip(self):
        return self._emit()

    def summary(self):
        return dict(memory=self.memory, imports=self.imports, exports=self.exports,
                    sections=[dict(id=s.kind, name=s.name, file_range=[s.start, s.end],
                                   payload_range=[s.body, s.end], bytes=len(s.payload))
                              for s in self.sections],
                    opaque_body_ranges=self.bodies,
                    segments=[dict(index=i, offset=w.offset, memory_range=[w.offset, w.stop],
                                   file_range=[w.start, w.body + len(w.data)],
                                   payload_range=[w.body, w.body + len(w.data)],
                                   bytes=len(w.data), sha256=digest(w.data), zero=not any(w.data))
                              for i, w in enumerate(self.segments)])

    def blockers(self, fresh_zero, snapshot=None):
        reasons = []
        if fresh_zero is not True:
            reasons.append("fresh_zero_required")
        if any(s.kind == 0 and s.name != "target_features" for s in self.sections):
            reasons.append("unknown_custom_metadata")
        if not self.segments:
            return reasons + ["no_active_data"]
        z = self.segments[-1]
        if not z.data or any(z.data):
            reasons.append("expected_nonempty_zero_tail")
        if any(w.data and w.offset < z.stop and z.offset < w.stop for w in self.segments[:-1]):
            reasons.append("prior_overlap")
        if snapshot is not None:
            if len(snapshot) < self.memory["min_bytes"] or any(snapshot[z.offset:z.stop]):
                reasons.append("host_range_not_fresh")
        data = next(s for s in self.sections if s.kind == 11)
        if (data.header != b"\x0b" + encode(len(data.payload)) or
                self.count_bytes != encode(len(self.segments)) or
                any(w.header != b"\0A" + encode(w.offset, 64) + b"\x0b" + encode(len(w.data))
                    for w in self.segments)):
            reasons.append("noncanonical_data_frame")
        return reasons


def read_memory(r, ir, imported):
    require(ir.memory is None, "multiple_memories")
    flags = r.byte()
    require(flags in (0, 1), "unsupported_memory")
    low = r.number()
    high = r.number() if flags else None
    require(low <= (65536 if high is None else high) <= 65536, "memory_limits")
    ir.memory = dict(imported=imported, min_pages=low, max_pages=high, min_bytes=low * 65536)


def read_section(k, r, ir):
    if k == 12:
        raise Refused("data_count_or_consumers")
    if k == 0:
        name = r.name()
        r.take(r.end - r.pos)
        return name
    if k == 11:
        start = r.pos
        n = r.count(LIMITS["segments"])
        ir.count_bytes = r.data[start:r.pos]
        for _ in range(n):
            start = r.pos
            require(r.number() == 0, "expected_active_memory_zero")
            offset = r.const()
            size = r.number()
            require(ir.memory is not None and 0 <= offset and
                    offset + size <= ir.memory["min_bytes"], "data_bounds")
            ir.segments.append(Segment(start, r.data[start:r.pos], offset, r.take(size)))
        return None
    for _ in range(r.count()):
        if k == 1:
            require(r.byte() == 0x60, "expected_function_type")
            for _ in range(2):
                require(all(b in (0x7f, 0x7e) for b in r.take(r.count())), "unsupported_type")
        elif k == 2:
            module, name, kind = r.name(), r.name(), r.byte()
            entry = dict(module=module, name=name)
            if kind == 0:
                entry.update(kind="function", type_index=r.number())
            elif kind == 2:
                entry.update(kind="memory")
                read_memory(r, ir, True)
            else:
                raise Refused("unsupported_import")
            ir.imports.append(entry)
        elif k == 3:
            r.number()  # The engine checks all type and function indices.
        elif k == 5:
            read_memory(r, ir, False)
        elif k == 6:
            require(r.byte() == 0x7f and r.byte() in (0, 1), "unsupported_global")
            r.const()
        elif k == 7:
            name, kind = r.name(), r.byte()
            require(kind in (0, 2, 3), "unsupported_export")
            ir.exports.append(dict(name=name, kind={0: "function", 2: "memory", 3: "global"}[kind],
                                   index=r.number()))
        elif k == 10:
            length = r.number()
            start = r.pos
            require(length > 0 and r.take(length)[-1] == 11, "body_end")
            ir.bodies.append((start, r.pos))
    return None


def parse(data):
    """Structural reader only. Never infer engine validity from this result."""
    require(len(data) <= LIMITS["input_bytes"], "input_limit")
    r = Reader(data)
    require(r.take(8) == MAGIC, "expected_wasm_v1")
    ir = Module()
    rank = -1
    while r.pos < r.end:
        require(len(ir.sections) < LIMITS["sections"], "section_limit")
        start = r.pos
        k = r.byte()
        if k:
            require(k in ORDER, "unsupported_section")
            require(ORDER.index(k) > rank, "section_order")
            rank = ORDER.index(k)
        size = r.number()
        pos = r.pos
        payload = r.take(size)
        sub = Reader(data, pos, r.pos)
        name = read_section(k, sub, ir)
        require(sub.pos == sub.end, "section_trailing_bytes")
        ir.sections.append(Section(k, start, data[start:pos], payload, name))
    return ir


def validate(data):
    script = "process.exit(WebAssembly.validate(require('fs').readFileSync(0)) ? 0 : 1)"
    result = subprocess.run(["node", "-e", script], input=data, capture_output=True,
                            env={"PATH": os.environ["PATH"]}, timeout=LIMITS["validation_seconds"])
    require(result.returncode == 0, "engine_validation_failed")


def check_frame(ir, source, output):
    section = next(s for s in ir.sections if s.kind == 11)
    z = ir.segments[-1]
    args = [len(source), section.start, section.end, ir.memory["min_bytes"], z.offset, len(z.data)]
    for w in ir.segments[:-1]:
        args.extend([w.offset, w.body, len(w.data)])
    result = subprocess.run(["lean", "-DwarningAsError=true", "--run", "runtime/WasmFrame.lean",
                             *map(str, args)], cwd=ROOT, input=source + output, capture_output=True,
                            timeout=LIMITS["frame_seconds"])
    require(result.returncode == 0 and result.stdout == b"frame matched\n" and not result.stderr,
            "lean_frame_refused")


def process(source, *, elide=False, fresh_zero=False, snapshot=None):
    ir = parse(source)
    validate(source)
    original = ir.round_trip()
    require(original == source, "round_trip_mismatch")
    reasons = ir.blockers(fresh_zero, snapshot)
    if elide and reasons:
        raise Refused(",".join(reasons))
    output = original
    if elide:
        output = ir._emit(cut=True)
        require(len(output) < len(source), "no_saving")
        validate(output)
        retained = parse(output).segments
        require([(w.header, w.data) for w in retained] ==
                [(w.header, w.data) for w in ir.segments[:-1]], "retained_records_changed")
        check_frame(ir, source, output)
    report = {
        "schema": "sloprove-wasm-v1", "pass": "elide-zero-active-v1" if elide else "round-trip",
        "input_sha256": digest(source), "output_sha256": digest(output),
        "input_bytes": len(source), "output_bytes": len(output), "saved_bytes": len(source)-len(output),
        "assumptions": {"fresh_zero": fresh_zero, "requires_fresh_zero": elide},
        "checks": {"node_validate_input": True, "node_validate_output": True,
                   "byte_round_trip": True, "data_count_absent": True,
                   "snapshot_checked": snapshot is not None and bool(ir.segments),
                   "lean_min_bytes": ir.memory["min_bytes"] if elide else None,
                   "lean_frame": elide, "removed_index": len(ir.segments)-1 if elide else None},
        "proof_scope": ("RuntimeFrame.checked_frame and checked_initialization bind both frames "
                        "to the decoded data start and memory minimum and prove equal byte overlays "
                        "given a fresh zero range. RuntimeFrame.checked_data recovers both write "
                        "lists and the suffix in the Lean model for at most 64 records with "
                        "nonnegative i32 offsets. Standard decoding, host, engine, CLI and Wasm "
                        "execution are outside the proof." if elide else
                        "No proof claimed for inspection or round trip."),
        "limits": LIMITS, "ir": ir.summary(), "unsupported": reasons,
    }
    return output, report


def read_file(path):
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW), "rb") as stream:
        require(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), "regular_file_required")
        data = stream.read(LIMITS["input_bytes"] + 1)
        require(len(data) <= LIMITS["input_bytes"], "input_limit")
        return data


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("input")
    parser.add_argument("-o", "--output", help="create a new file, default report only")
    parser.add_argument("--elide-zero-active", action="store_true")
    parser.add_argument("--fresh-zero", action="store_true", help="assert initial zeroes in the cut")
    args = parser.parse_args()
    try:
        output, report = process(read_file(args.input), elide=args.elide_zero_active,
                                 fresh_zero=args.fresh_zero)
        if args.output:
            with open(args.output, "xb") as stream:
                stream.write(output)
        print(json.dumps(report, sort_keys=True))
    except (Refused, OSError, subprocess.TimeoutExpired) as error:
        reason = str(error) if isinstance(error, Refused) else type(error).__name__
        print(json.dumps({"unsupported": reason.split(",")}), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
