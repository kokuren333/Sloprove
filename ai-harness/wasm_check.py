"""Check one proposed deletion against existing bytes. Never emit a module."""
from dataclasses import dataclass
from hashlib import sha256

MAX_BYTES = 4096
PAGE = 65536
PASS = "elide-zero-active-v1"
PINS = {
    "original": "86704bb0cd1c6f56d6f3de0c49af77a6011a15ad0e545132535894e470b1eca2",
    "pilot": "b04b9be52dbda4c9902390048450db0cbb6c22d25d7a4e6a7d6751ea44f29f74",
    "normal": "f663079d958225b7aa4dac92302df177cb700d66b3a294aeb9c1940a28186ea0",
    "binaryen": "0aa0223b66c5e3f59e14c1bdad6e1457f95690aa7acd549d7eaff3e5dcae9d03",
    "fib2-O2": "e757de609b9a6af88d3a4d4b6b0a6cf32c4f099dd3862773669a300d77d30337",
    "fib2-Oz": "bff9238b1d2fc15b0b8adc89f7979da6acf787744af8be872e456beb6afded5a",
    "fib2-binaryen": "a2c88ec78ebdcb36f0fc327a46bd5b60994b0dcabc9906ce23ecbc55085a0897",
}


def digest(data):
    return sha256(data).hexdigest()


class Refusal(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Refusal(reason)


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        start = self.pos
        require(start + n <= len(self.data), "truncated")
        self.pos += n
        return self.data[start:self.pos]

    def number(self, signed=False):
        # Canonical unsigned lengths or nonnegative signed i32.const only.
        value = 0
        for shift in range(0, 35, 7):
            b = self.take(1)[0]
            value |= (b & 127) << shift
            if b < 128:
                require(not signed or b < 64, "negative offset")
                require(value < (1 << (31 if signed else 32)), "integer overflow")
                require(not shift or value >= 1 << (shift - int(signed)), "padded integer")
                return value
        raise Refusal("integer too long")

    def vector(self):
        return self.take(self.number())

    def done(self):
        return self.pos == len(self.data)


@dataclass(frozen=True)
class Segment:
    offset: int
    payload: bytes

    @property
    def end(self):
        return self.offset + len(self.payload)


@dataclass(frozen=True)
class Layout:
    before: bytes
    segments: tuple[Segment, ...]
    after: bytes


def check_imports(body):
    reader = Reader(body)
    count = reader.number()
    require(1 <= count <= 7, "import count")
    for i in range(count):
        require(reader.vector() == b"env", "import module")
        field = reader.vector()
        if i < count - 1:
            require(reader.take(1) == b"\0", "function import")
            reader.number()
        else:
            # Memory32, unshared, minimum = maximum = one ordinary page.
            require(field == b"memory" and reader.take(4) == b"\x02\x01\x01\x01",
                    "memory contract")
    require(reader.done(), "extra imports")


def inspect(data):
    """Opaque code is allowed only on pinned inputs, validated separately by Node."""
    require(type(data) is bytes and len(data) <= MAX_BYTES, "module size")
    r = Reader(data)
    require(r.take(8) == b"\0asm\x01\0\0\0", "header")
    sections = []
    while not r.done():
        start = r.pos
        kind = r.take(1)[0]
        require(kind != 12, "data count")
        require(len(sections) < 8, "section count")
        sections.append((kind, start, r.vector(), r.pos))
    kinds = tuple(section[0] for section in sections)
    if kinds == (1, 3, 5, 7, 10, 0):
        require(digest(data) == PINS["fib2-O2"], "unknown kernel")
        return Layout(data, (), b"")
    if kinds == (1, 2, 3, 6, 7, 10, 11, 0):
        require(digest(data) in (PINS["original"], PINS["pilot"]), "unknown game")
    else:
        # Self-contained controls have just a memory import and data, no code.
        require(kinds == (2, 11) and sections[0][2][:1] == b"\x01", "unknown layout")
    check_imports(sections[kinds.index(2)][2])
    _, start, body, end = sections[kinds.index(11)]
    r = Reader(body)
    count = r.number()
    require(count <= 3, "segment count")
    segments = []
    for _ in range(count):
        require(r.take(2) == b"\x00\x41", "expected active i32.const")
        offset = r.number(signed=True)
        require(r.take(1) == b"\x0b", "offset expression")
        seg = Segment(offset, r.vector())
        require(seg.end <= PAGE, "possible trap")
        segments.append(seg)
    require(r.done(), "extra data")
    return Layout(data[:start], tuple(segments), data[end:])


def check_plan(source, pilot, index, fresh_zero):
    """None means keep. No descriptor, proposed size or model verdict is trusted."""
    layout = inspect(source)
    if index is None:
        return source
    require(type(index) is int and 0 <= index < len(layout.segments), "absent segment")
    require(fresh_zero is True, "fresh_zero required")
    require(index == len(layout.segments) - 1, "would shift indices")
    last = layout.segments[index]
    require(last.payload and not any(last.payload), "not a nonempty zero segment")
    for prev in layout.segments[:index]:
        require(prev.end <= last.offset or last.end <= prev.offset, "prior write")
    # Canonical encodings make equality here exact, including both opaque regions.
    target = inspect(pilot)
    require(target == Layout(layout.before, layout.segments[:index], layout.after),
            "different edit")
    require(len(pilot) < len(source), "no saving")
    return pilot
