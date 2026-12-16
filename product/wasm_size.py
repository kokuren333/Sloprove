"""Structural checks and one size rewrite. No Wasm execution or filesystem access."""

LIMITS = dict(input_bytes=1048576, sections=32, imports=128, segments=1024,
              leb_bytes=5, validation_seconds=5)
HEADER = b"\0asm\x01\0\0\0"


class Refused(ValueError):
    pass


def uleb(n):
    out = bytearray()
    while n >= 128:
        out.append(128 | (n & 127))
        n >>= 7
    out.append(n)
    return bytes(out)


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        start = self.pos
        if start + n > len(self.data):
            raise Refused("truncated")
        self.pos += n
        return self.data[start:self.pos]

    def byte(self):
        return self.take(1)[0]

    def integer(self, signed=False):
        value = 0
        for i in range(LIMITS["leb_bytes"]):
            b = self.byte()
            value |= (b & 127) << (7 * i)
            if b < 128:
                if signed and b & 64:
                    value -= 1 << (7 * (i + 1))
                if (-(1 << 31) <= value < 1 << 31 if signed else 0 <= value < 1 << 32):
                    return value
                break
        raise Refused("invalid_leb32")

    def vector(self):
        return self.take(self.integer())

    def finish(self):
        if self.pos != len(self.data):
            raise Refused("trailing_section_bytes")


def read_memory(read):
    flags = read.byte()
    if flags not in (0, 1):
        raise Refused("requires_unshared_memory32")
    minimum = read.integer()
    maximum = read.integer() if flags else 65536
    if not minimum <= maximum <= 65536:
        raise Refused("memory_limits")
    return minimum


def layout(module):
    read = Reader(module)
    if read.take(8) != HEADER:
        raise Refused("wasm_v1_required")
    memories = []
    data = None
    previous = 0
    sections = 0
    while read.pos < len(module):
        sections += 1
        if sections > LIMITS["sections"]:
            raise Refused("too_many_sections")
        start = read.pos
        kind = read.byte()
        section = Reader(read.vector())
        if kind == 0:
            if section.vector() != b"target_features":
                raise Refused("unsupported_custom_section")
            continue
        if kind == 12:
            raise Refused("data_count")
        if kind not in (1, 2, 3, 5, 6, 7, 8, 10, 11) or kind <= previous:
            raise Refused("unsupported_section_or_order")
        previous = kind
        if kind == 2:
            count = section.integer()
            if count > LIMITS["imports"]:
                raise Refused("too_many_imports")
            for _ in range(count):
                section.vector()  # module and field names are validated by Node
                section.vector()
                desc = section.byte()
                if desc == 0:
                    section.integer()
                elif desc == 2:
                    memories.append((read_memory(section), True))
                else:
                    raise Refused("unsupported_import")
            section.finish()
        elif kind == 5:
            if section.integer() != 1:
                raise Refused("requires_one_memory")
            memories.append((read_memory(section), False))
            section.finish()
        elif kind == 11:
            data = start, read.pos, section
    if len(memories) != 1:
        raise Refused("requires_one_memory")
    return *memories[0], data


def optimize(module, fresh_zero):
    """Call only between independent engine checks of input and output."""
    if len(module) > LIMITS["input_bytes"]:
        raise Refused("too_large")
    pages, imported, data = layout(module)
    info = dict(imported_memory=imported, minimum_pages=pages, segments=0, removed=None)
    if data is None:
        return module, info, "no_data"

    start, end, section = data
    count = section.integer()
    info["segments"] = count
    if count > LIMITS["segments"]:
        raise Refused("too_many_segments")
    first = section.pos
    earlier = []
    for index in range(count):
        record = section.pos
        flags = section.integer()
        if flags not in (0, 2) or (flags == 2 and section.integer() != 0):
            raise Refused("requires_active_memory_zero")
        if section.byte() != 0x41:
            raise Refused("requires_i32_const")
        offset = section.integer(signed=True) & 0xffffffff
        if section.byte() != 0x0b:
            raise Refused("requires_i32_const")
        payload = section.vector()
        stop = offset + len(payload)  # mathematical addition, no address wrap
        if stop > pages * 65536:
            raise Refused("outside_minimum_memory")
        if index < count - 1 and payload:
            earlier.append((offset, stop))
    section.finish()
    if not count or not payload or any(payload):
        return module, info, "no_final_zero_payload"
    if any(lo < stop and offset < hi for lo, hi in earlier):
        raise Refused("earlier_write")
    if imported and not fresh_zero:
        raise Refused("import_requires_fresh_zero")

    # All earlier indices and their original encodings survive. No data count
    # plus engine validation excludes data indices in code.
    body = uleb(count - 1) + section.data[first:record]
    replacement = b"\x0b" + uleb(len(body)) + body if count > 1 else b""
    output = module[:start] + replacement + module[end:]
    info["removed"] = dict(index=count - 1, offset=offset, payload_bytes=len(payload),
                           record_bytes=len(section.data) - record)
    return output, info, None
