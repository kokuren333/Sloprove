"""Preview or write a smaller Wasm module. See EVIDENCE.md for the host contract."""
import argparse
from dataclasses import asdict, dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess


HEADER = b"\0asm\1\0\0\0"
MAX_BYTES = 1 << 20
MAX_PAGES = 16
MAX_ITEMS = 256
PAGE = 65536
PASS = "elide-zero-active-v1"
FOLD_PASS = "fold-i32-compare-eqz-v1"
CHECK_BYTES = 8192
CHECK_TIMEOUT = 10
CHECKER = Path(__file__).resolve().with_name("WasmCheck.lean")
PROOF_SCOPE = {
    PASS: ("Lean WasmCheck.accept_sound: exact reconstruction and successful equal "
           "active writes on fresh zero memory of at least one page"),
    FOLD_PASS: ("Lean WasmCheck.accept_sound: exact reconstruction, straight-line i32 "
                "stack equivalence and identical dispatch when a folded chain directly "
                "feeds an empty-result if with unchanged arms, up to block entry. "
                "For the exact fib2 loop header, this includes local.get 0 and "
                "i32.const 2 given an initialized i32 local zero"),
}


class Refusal(ValueError):
    """A failed precondition leaves the input unchanged."""


def require(ok, reason):
    if not ok:
        raise Refusal(reason)


def validate(blob):
    # Only validate. Never instantiate caller-supplied bytes.
    script = 'process.exit(WebAssembly.validate(require("node:fs").readFileSync(0)) ? 0 : 1)'
    try:
        result = subprocess.run(["node", "-e", script], input=blob, timeout=5,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise Refusal("validator unavailable") from exc
    require(result.returncode == 0, "validation failed")


def require_witness(blob, output, *, fresh_zero):
    """Recheck the fixed Lean source and replay the complete pair as binary data."""
    require(len(output) < len(blob) <= CHECK_BYTES, "Lean witness size limit")
    mode = "fresh" if fresh_zero is True else "fold"
    try:
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", "--run", CHECKER, mode, str(len(blob))],
            cwd=CHECKER.parent, input=blob + output, capture_output=True, timeout=CHECK_TIMEOUT)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise Refusal("Lean checker unavailable") from exc
    require(result.returncode == 0 and not result.stderr and
            result.stdout in (b"ACCEPT\n", b"REFUSE\n"), "Lean checker failed")
    require(result.stdout == b"ACCEPT\n", "Lean witness refused")


def uleb(value):
    buf = bytearray()
    while value >= 128:
        buf.append(128 | (value & 127))
        value >>= 7
    buf.append(value)
    return bytes(buf)


def vector(data):
    return uleb(len(data)) + data


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, size):
        start = self.pos
        require(start + size <= len(self.data), "truncated field")
        self.pos += size
        return self.data[start:self.pos]

    def byte(self):
        return self.take(1)[0]

    def integer(self, signed=False, bits=32):
        value = 0
        for shift in range(0, bits, 7):
            b = self.byte()
            value |= (b & 127) << shift
            if b < 128:
                if signed and b & 64:
                    value -= 1 << (shift + 7)
                low = -(1 << (bits - 1)) if signed else 0
                require(low <= value < low + (1 << bits), "integer overflow")
                return value
        raise Refusal("integer too long")

    def vector(self):
        return self.take(self.integer())

    def count(self):
        n = self.integer()
        require(n <= MAX_ITEMS, "vector limit")
        return n

    def finish(self):
        require(self.pos == len(self.data), "trailing bytes")


def sections(blob):
    require(len(blob) <= MAX_BYTES, "input limit")
    r = Reader(blob)
    require(r.take(8) == HEADER, "unsupported header")
    previous = 0
    result = {}
    count = 0
    while r.pos < len(blob):
        count += 1
        require(count <= MAX_ITEMS, "section limit")
        start = r.pos
        kind = r.byte()
        body = r.vector()
        if kind == 0:
            # Avoid orphaned data names, relocations and unknown offset dependencies.
            require(Reader(body).vector() in (b"target_features", b"producers"),
                    "unsupported metadata")
        else:
            require(previous < kind <= 11, "unsupported section order or data count")
            previous = kind
            result[kind] = (start, body, r.pos)
    return result


def memory_bytes(parts):
    pages = []

    def memory(r):
        flag = r.byte()
        require(flag in (0, 1), "unsupported memory type")
        minimum = r.integer()
        require(1 <= minimum <= MAX_PAGES, "minimum page limit")
        if flag:
            require(minimum <= r.integer() <= 65536, "invalid maximum")
        pages.append(minimum)

    if 2 in parts:
        r = Reader(parts[2][1])
        for _ in range(r.count()):
            r.vector()
            r.vector()
            kind = r.byte()
            if kind == 0:
                r.integer()
            elif kind == 2:
                memory(r)
            else:
                raise Refusal("unsupported import")
        r.finish()
    if 5 in parts:
        r = Reader(parts[5][1])
        for _ in range(r.count()):
            memory(r)
        r.finish()
    require(len(pages) == 1, "expected one memory")
    return pages[0] * PAGE


def segments(body, capacity):
    r = Reader(body)
    result = []
    for _ in range(r.count()):
        start = r.pos
        mode = r.integer()
        require(mode == 0 or (mode == 2 and r.integer() == 0), "unsupported data mode")
        require(r.byte() == 0x41, "dynamic offset")
        offset = r.integer(signed=True)
        require(r.byte() == 0x0B, "offset expression")
        data = r.vector()
        require(0 <= offset and offset + len(data) <= capacity, "outside minimum memory")
        result.append((offset, data, body[start:r.pos]))
    r.finish()
    return result


@dataclass(frozen=True)
class Plan:
    input_sha256: str
    segment_index: int
    offset: int
    length: int


def inspect(blob, fresh_zero):
    require(fresh_zero is True, "fresh_zero required")
    parts = sections(blob)
    require(11 in parts, "no data")
    capacity = memory_bytes(parts)
    start, body, end = parts[11]
    rows = segments(body, capacity)
    require(rows, "no segments")
    offset, data, _ = rows[-1]
    require(data and not any(data), "no final nonempty zero segment")
    for prior, payload, _ in rows[:-1]:
        require(not payload or prior + len(payload) <= offset or prior >= offset + len(data),
                "earlier write overlaps")
    validate(blob)
    plan = Plan(sha256(blob).hexdigest(), len(rows) - 1, offset, len(data))
    return plan, capacity, rows, start, end


def propose(blob, *, fresh_zero=False):
    try:
        return inspect(blob, fresh_zero)[0]
    except Refusal:
        return None


def initial_image(capacity, rows):
    image = bytearray(capacity)
    for offset, data, _ in rows:
        image[offset:offset + len(data)] = data
    return image


def report(blob, output, fresh_zero, checks, plan=None, pass_name=PASS):
    scope = "unchanged, no witness adopted"
    if checks.get("lean_witness"):
        scope = PROOF_SCOPE[pass_name] + ". Excludes host, CLI and full Wasm semantics."
    return {
        "schema": "sloprove-wasm-v1", "pass": pass_name,
        "input_sha256": sha256(blob).hexdigest(), "input_bytes": len(blob),
        "output_sha256": sha256(output).hexdigest(), "output_bytes": len(output),
        "changed": output != blob, "plan": plan,
        "assumptions": {"fresh_zero": fresh_zero is True},
        "checks": checks, "proof_scope": scope,
    }


def optimize(blob, *, fresh_zero=False, plan=None):
    """Regenerate all edits from the input, even when given a prior proposal."""
    try:
        expected, capacity, rows, start, end = inspect(blob, fresh_zero)
        if plan is not None:
            require(type(plan) is Plan and type(plan.input_sha256) is str and
                    all(type(v) is int for v in (plan.segment_index, plan.offset, plan.length))
                    and plan == expected, "stale or invalid plan")
        body = uleb(expected.segment_index) + b"".join(row[2] for row in rows[:-1])
        output = blob[:start] + b"\x0b" + vector(body) + blob[end:]
        require(len(output) < len(blob), "no size gain")
        validate(output)
        out_start, out_body, out_end = sections(output)[11]
        kept = segments(out_body, capacity)
        require(output[:out_start] == blob[:start] and output[out_end:] == blob[end:]
                and kept == rows[:-1], "unexpected edit")
        require(initial_image(capacity, rows) == initial_image(capacity, kept),
                "initial memory differs")
        require_witness(blob, output, fresh_zero=fresh_zero)
    except Refusal as err:
        return blob, report(blob, blob, fresh_zero, {"fallback": str(err)})
    checks = {"input_valid": True, "output_valid": True, "exact_edit": True,
              "minimum_memory_equal": True, "smaller": True, "lean_witness": True}
    return output, report(blob, output, fresh_zero, checks, asdict(expected))


def decode_body(body):
    """Read a closed instruction subset. Node checks types, control nesting and indices."""
    r = Reader(body)
    for _ in range(r.count()):
        r.integer()
        require(r.byte() in (0x7F, 0x7E), "unsupported locals")
    locals_ = body[:r.pos]
    ops = []
    while r.pos < len(body):
        require(len(ops) < 65536, "instruction limit")
        start = r.pos
        op = r.byte()
        if op in (2, 3, 4):
            require(r.byte() in (0x40, 0x7F, 0x7E), "unsupported block type")
        elif op in (0x0C, 0x0D, 0x10) or 0x20 <= op <= 0x24:
            r.integer()
        elif 0x28 <= op <= 0x3E:
            require(r.integer() <= 3, "unsupported memory argument")
            r.integer()
        elif op in (0x41, 0x42):
            r.integer(signed=True, bits=32 if op == 0x41 else 64)
        else:
            require(op in (0, 1, 5, 0x0B, 0x0F, 0x1A, 0x1B)
                    or 0x45 <= op <= 0xC4, "unsupported opcode")
        ops.append(body[start:r.pos])
    return locals_, ops


# i32.eq, ne, lt_s, lt_u, gt_s, gt_u, le_s, le_u, ge_s, ge_u.
INVERSE = dict(zip(range(0x46, 0x50), bytes.fromhex("47 46 4e 4f 4c 4d 4a 4b 48 49")))


def signature(ops):
    # Independently encode each comparison by ordering domain and its truth
    # table on less/equal/greater. An eqz on a predicate inverts all three bits.
    result = []
    for token in ops:
        opcode = token[0]
        if 0x46 <= opcode <= 0x4F:
            domain = "eq" if opcode < 0x48 else ("signed" if opcode % 2 == 0 else "unsigned")
            mask = (2, 5, 1, 1, 4, 4, 3, 3, 6, 6)[opcode - 0x46]
            result.append((domain, mask))
        elif token == b"\x45" and result and isinstance(result[-1], tuple):
            domain, mask = result[-1]
            result[-1] = (domain, mask ^ 7)
        else:
            result.append(token)
    return result


def fold_body(body):
    locals_, ops = decode_body(body)
    folded = []
    for token in ops:
        if token == b"\x45" and folded and folded[-1][0] in INVERSE:
            folded[-1] = bytes([INVERSE[folded[-1][0]]])
        else:
            folded.append(token)
    if len(ops) == len(folded):
        return body, 0
    output = locals_ + b"".join(folded)
    new_locals, decoded = decode_body(output)
    require(locals_ == new_locals and signature(ops) == signature(decoded),
            "comparison mismatch")
    return output, len(ops) - len(folded)


def fold_comparisons(blob):
    try:
        parts = sections(blob)
        require(10 in parts, "no code")
        start, body, end = parts[10]
        r = Reader(body)
        count = r.count()
        code = bytearray(body[:r.pos])
        removed = 0
        for _ in range(count):
            old_start = r.pos
            replacement, changes = fold_body(r.vector())
            code.extend(vector(replacement) if changes else body[old_start:r.pos])
            removed += changes
        r.finish()
        require(removed, "no eligible comparisons")
        output = blob[:start] + b"\x0a" + vector(bytes(code)) + blob[end:]
        require(len(output) < len(blob), "no size gain")
        validate(blob)
        validate(output)
        require_witness(blob, output, fresh_zero=False)
    except Refusal as err:
        return blob, report(blob, blob, False, {"fallback": str(err)}, pass_name=FOLD_PASS)
    checks = {"input_valid": True, "output_valid": True,
              "comparison_signatures_equal": True, "smaller": True, "lean_witness": True}
    return output, report(blob, output, False, checks, {"eqz_removed": removed}, FOLD_PASS)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("input", type=Path, help="Wasm v1, at most 1 MiB, edits up to 8192 bytes")
    parser.add_argument("-o", "--output", type=Path, help="create a new file, even on fallback")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fresh-zero", action="store_true",
                      help="assert exclusive zeroed memory before data initialization")
    mode.add_argument("--fold-comparisons", action="store_true",
                      help="only invert i32 comparisons followed by i32.eqz")
    args = parser.parse_args()
    try:
        with args.input.open("rb") as source:
            blob = source.read(MAX_BYTES + 1)
        if len(blob) > MAX_BYTES:
            parser.error("input exceeds 1 MiB")
        if args.fold_comparisons:
            output, info = fold_comparisons(blob)
        else:
            output, info = optimize(blob, fresh_zero=args.fresh_zero)
        if args.output:
            with args.output.open("xb") as target:
                target.write(output)
    except OSError as err:
        parser.error(err.strerror)
    print(json.dumps(info, sort_keys=True))


if __name__ == "__main__":
    main()
