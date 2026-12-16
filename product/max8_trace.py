"""Instrument disposable copies of the local straight-line Max8 functions."""

import ctypes
import re


# Accept only register operations and bounded loads from the window. No
# branches, writes, PC-relative operands, stack references or use of R8.
GPR = r"(?:eax|ecx|edx|esi)"
XMM = r"xmm(?:[0-9]|1[0-5])"
WORD = r"DWORD PTR \[rdi(?:\+0x(?:4|8|c|10|14|18|1c))?\]"
VECTOR = r"XMMWORD PTR \[rdi(?:\+0x(?:4|8|c|10))?\]"
BODY = re.compile("|".join([
    rf"(?:mov|cmp|cmovl|cmovg) {GPR},(?:{GPR}|{WORD})",
    rf"movd {XMM},(?:{GPR}|{WORD})", rf"movd {GPR},{XMM}",
    rf"movdqu {XMM},{VECTOR}",
    rf"(?:movdqa|pcmpgtd|pand|pandn|por) {XMM},{XMM}",
    rf"pshufd {XMM},{XMM},0x[0-9a-f]{{1,2}}",
    rf"psrldq {XMM},0x[0-9a-f]{{1,2}}",
]))


def supported(chunks, ops, limits):
    return (1 < len(ops) == len(chunks) <= limits["max_original_instructions"]
            and sum(map(len, chunks)) <= limits["max_original_bytes"]
            and ops[-1] == "ret" and chunks[-1] == b"\xc3"
            and all(BODY.fullmatch(op) for op in ops[:-1]))


def skipped(limits, reason):
    return dict(method=limits["method"], status="skipped", correct=None,
                metrics={}, reason=reason)


def plan(chunks, ops, capture_joins, sse2=False):
    # Save the second argument before a tree can overwrite ESI. MOV and LEA
    # preserve the comparison flags even between a CMP and a later CMOV.
    steps = [("mov r8,rsi", None)]
    offset = 0
    stage = 0
    for i, (raw, op) in enumerate(zip(chunks, ops)):
        steps.append((f"mov DWORD PTR [r8],{offset:#x}", None))
        steps.append((op, raw))
        if sse2 and op == "por xmm0,xmm2":
            # R8 points to record i. Put three unaligned snapshots after all records.
            displacement = 8 * (len(ops) - i) + 16 * stage
            steps.append((f"movdqu XMMWORD PTR [r8+{displacement:#x}],xmm0", None))
            stage += 1
        elif capture_joins and op.startswith("cmovl "):
            dst = op.split()[1].split(",")[0]
            steps.append((f"mov DWORD PTR [r8+0x4],{dst}", None))
        if op != "ret":
            steps.append(("lea r8,[r8+0x8]", None))
        offset += len(raw)
    if sse2 and stage != 3:
        raise ValueError("invalid vector trace layout")
    return steps


def render(steps):
    for op, raw in steps:
        yield op if raw is None else ".byte " + ",".join(map(str, raw))


def check_copy(steps, parts, listing):
    if len(steps) != len(parts) or len(steps) != len(listing):
        raise ValueError("incomplete instrumented copy")
    for (op, raw), part, text in zip(steps, parts, listing):
        if op != text or (raw is not None and raw != part):
            raise ValueError("instrumented copy mismatch")


def joins(tree, xs):
    """Postorder oracle over the pinned tree, independent of register allocation."""
    values = []

    def visit(t):
        if type(t) is int:
            return xs[t]
        value = max(visit(t[0]), visit(t[1]))
        values.append(value)
        return value

    visit(tree)
    return values


def lane_oracle(xs):
    # Independent index sets for each stage, including the redundant high lanes.
    halves = [max(xs[i], xs[i + 4]) for i in range(4)]
    pairs = [max(xs[0:2] + xs[4:6])] * 2 + [max(xs[2:4] + xs[6:8])] * 2
    return [halves, pairs, [max(xs)] * 4]


def replay(fn, chunks, ops, tree, windows, expected, limits, sse2=False):
    offsets = []
    cursor = 0
    for raw in chunks:
        offsets.append(cursor)
        cursor += len(raw)
    slots = [i for i, op in enumerate(ops) if op.startswith("cmovl ")] if tree else []
    end = 2 * len(ops)
    record = ctypes.c_int32 * (end + (12 if sse2 else 0))
    if (len(windows) != len(expected) or not windows
            or ctypes.sizeof(record) != limits["record_bytes"] * len(ops) + (48 if sse2 else 0)
            or ctypes.sizeof(record) > limits["record_bytes"] * limits["max_original_instructions"]
            or (sse2 and (tree is None or slots))
            or (not sse2 and tree is not None and len(slots) != 7)):
        raise ValueError("invalid trace layout")
    counts, values, snapshots = [], [], []
    for xs, answer in zip(windows, expected):
        log = record(*([-1] * end))
        if sse2:
            stages = lane_oracle(xs)
            log[end:] = [~v for stage in stages for v in stage]
        if tree is not None:
            wanted = joins(tree, xs)
            # Even a missing write of zero or INT_MIN must fail comparison.
            for i, value in zip(slots, wanted):
                log[2 * i + 1] = ~value
        result = fn((ctypes.c_int32 * 8)(*xs), log)
        seen = log[:end:2]
        if seen != offsets or result != answer:
            raise ValueError("trace path or return mismatch")
        counts.append(sum(offset >= 0 for offset in seen))
        if tree is not None:
            if sse2:
                lanes = [log[i:i+4] for i in range(end, end + 12, 4)]
                if lanes != stages:
                    raise ValueError("trace lane mismatch")
                snapshots.append(lanes)
                a, b, c = lanes
                actual = [a[0], a[1], b[0], a[2], a[3], b[2], c[0]]
            else:
                actual = [log[2 * i + 1] for i in slots]
            if actual != wanted:
                raise ValueError("trace join mismatch")
            values.append(actual)
    trace = dict(method=limits["method"], status="measured", correct=True,
                 calls=len(counts), per_call=counts, offsets=seen,
                 join_values=values if tree is not None else None,
                 metrics=dict(observed_instructions=sum(counts)))
    if sse2:
        trace.update(lane_values=snapshots, log_bytes_per_call=ctypes.sizeof(record))
    return trace
