"""Paired, fixed-intent source proposals. Only the static Lean fixture runs."""
from collections import Counter
import re
from time import perf_counter_ns

from oracle import LANE, STREAM, check
from proposer import END, complete, token_counts

CUTS = (-64, -23, -1, 0, 7, 12, 63)
FORMS = {
    "compact": ("1:i32->bool:x<", ""),
    "explicit": ("1:i32->bool:lt(var(0),litInt(", "))"),
}
LIMIT = 48


def source(style, k):
    prefix, suffix = FORMS[style]
    return f"{prefix}{k}{suffix}"


def request(style, k, short):
    # Fix the shape only. The grammar is independent of the requested cutoff.
    prefix, suffix = FORMS[style]
    grammar = f'root ::= "{prefix}" ("0" | "-"? [1-9] [0-9]{{0,9}})'
    if suffix:
        grammar += f' "{suffix}"'
    if short:
        text = f"<|im_start|>user\nReturn the predicate x<{k}<|im_end|>\n<|im_start|>assistant\n"
    else:
        text = ("<|im_start|>system\nWrite one signed predicate. Copy the threshold exactly."
                "<|im_end|>\n<|im_start|>user\n"
                f"below 3 = {source(style, 3)}\nbelow -5 = {source(style, -5)}\n"
                f"below {k} =<|im_end|>\n<|im_start|>assistant\n")
    return text, grammar


def source_tokens(command):
    """Measure canonical texts separately from sampled output (which may be wrong)."""
    start = perf_counter_ns()
    # A final EOS token would stop this completion build before prompt evaluation.
    sep = "<|im_start|>"
    counts = {}
    errors = 0
    for style in ("empty", *FORMS):
        texts = [source(style, k) if style != "empty" else "" for k in CUTS]
        _, n, sampled, error = complete(command, sep + sep.join(texts) + sep, 1)
        errors += error or n is None or sampled != 1
        counts[style] = n
    overhead = counts["empty"]
    if not errors and overhead not in (8, 9):
        errors += 1
    # Still run the oracle on probe failure. The launcher reports an incomplete trial.
    return {"canonical_tokens": {s: None if errors else counts[s] - overhead for s in FORMS},
            "input_tokens": None if errors else sum(counts.values()),
            "output_tokens": None if errors else len(counts), "errors": errors,
            "wall_us": (perf_counter_ns() - start) // 1000}


def payload(raw):
    # Preserve row positions even on failure. Never trim ambiguous trailing data.
    if raw is not None and raw.endswith(END):
        row = raw[:-len(END)]
        if re.fullmatch(rb"[ -~]{1,48}", row):
            return row.decode("ascii")
    return "!"


def propose(command, style, short=False):
    start = perf_counter_ns()
    rows = []
    stats = Counter(input_tokens=0, output_tokens=0, errors=0, retries=0)
    for k in CUTS:
        if command is None:
            rows.append(source(style, k))
            continue
        text, grammar = request(style, k, short)
        raw, inputs, outputs, error = complete(command, text, LIMIT, grammar)
        rows.append(payload(raw))
        if k == 7:
            stats["seven_input_tokens"] = inputs
            stats["seven_output_tokens"] = outputs
        stats["errors"] += error
        for key, n in (("input_tokens", inputs), ("output_tokens", outputs)):
            if n is None:
                stats[key] = None
            elif stats[key] is not None:
                stats[key] += n
    return rows, stats, perf_counter_ns() - start


def expected_replay(k):
    # Reconstruct both little-endian blocks independently of the Lean emitter.
    imm = (k & 4095) << 20
    pair = list((imm | 0x593).to_bytes(4, "little")) + [51, 37, 181, 0]
    single = list((imm | 0x52513).to_bytes(4, "little"))
    return pair, single, [int(x < k) for x in STREAM]


def evaluate(lean, style, batch, timed=False):
    rows, stats, generation_ns = batch
    start = perf_counter_ns()
    check(len(rows) == len(CUTS) and all(re.fullmatch(r"[ -~]{1,48}", r) for r in rows),
          "invalid batch")
    lines = lean("--run", LANE / "Predicate.lean", style, data="\n".join(rows))
    check(len(lines) == len(CUTS), "incomplete predicate fixture")
    for k, raw, line in zip(CUTS, rows, lines):
        status, result = line.split(" ", 1)
        check(status in ("ok", "invalid", "intent"), "unverified replay")
        correct = status == "ok"
        check(correct == (raw == source(style, k)), "intent or format disagreement")
        pair, single, expected = expected_replay(k)
        check(result == f"{k} {pair} {single} {expected}", "artifact or result mismatch")
        stats["cases"] += 1
        stats["correct"] += correct
        stats["rejected"] += not correct
        stats["invalid"] += status == "invalid"
        stats["wrong_intent"] += status == "intent"
        stats["unsafe"] += not correct
        stats["fallback"] += not correct
        if k == 7:
            stats["seven_correct"] = correct
            stats["seven_alerts_after_recovery"] = sum(expected)
    if timed:
        verify_ns = perf_counter_ns() - start
        stats["check_and_replay_us"] = verify_ns // 1000
        stats["wall_us"] = (generation_ns + verify_ns) // 1000
        tokens = (stats["input_tokens"], stats["output_tokens"])
        n = stats["correct"]
        stats["tokens_per_correct"] = sum(tokens) / n if n and None not in tokens else None
        stats["us_per_correct"] = stats["wall_us"] / n if n else None
    return dict(stats)


def policy_controls(lean, row, timed=False):
    """Replay a checked compact row without resampling or crediting another success."""
    start = perf_counter_ns()
    check(row == source("compact", 7), "policy controls require the original correct row")
    lines = lean("--run", LANE / "Predicate.lean", "policy", data=row)
    pair, single, bits = expected_replay(7)
    result = f"{pair} {single} {bits}"
    check(sum(bits) == 4 and lines == [
        f"current ok published 2 true {result}",
        "alone refused policy",
        f"retry policy published 2 false {result}",
        "terminal policy refused policy",
    ], "policy refusal, publication or recovery mismatch")
    stats = {"cases": len(lines), "offer_refusals": 3, "reference_attempts": 2,
             "reference_refusals": 1, "recovered": 1, "publications": 2,
             "alerts_per_publication": sum(bits), "terminal_publications": 0}
    if timed:
        stats["check_and_replay_us"] = (perf_counter_ns() - start) // 1000
    return stats


def rolling_controls(lean, row, timed=False):
    """Check the complete trace, including all charges and the exact terminal prefix."""
    start = perf_counter_ns()
    check(row == source("compact", 7), "rolling controls require the original correct row")
    lines = lean("--run", LANE / "Rolling.lean", data=row)
    pair, single, _ = expected_replay(7)
    permuted = tuple(STREAM[i] for i in (0, 4, 1, 5, 2, 6, 3))

    def rescan(xs):
        return [sum(x < 7 for x in xs[i:i+3]) for i in range(len(xs) - 2)]

    ordered, alternate = rescan(STREAM), rescan(permuted)
    check(ordered == [3, 3, 2, 1, 0] and alternate == [2, 1, 2, 1, 2],
          "unexpected rolling intent")

    def swap_observation(window, changed):
        i = window - 1
        original = [int(x < 7) for x in permuted[i:i+3]]
        count = alternate[i]
        check(original != changed and sum(original) == sum(changed) == count,
              "fault must change order while preserving count")
        incoming = int(permuted[i+3] < 7)
        check(count - changed[0] + incoming != alternate[i+1],
              "corrupt seed must change the next count")
        return f"({window}, {original}, {changed}, {count})"

    third = swap_observation(3, [0, 1, 1])
    fourth = swap_observation(4, [1, 0, 0])
    check(lines == [
        f"bound 2 {pair} {single}",
        f"inputs {list(STREAM)} {list(permuted)}",
        "stale refused policy",
        "changed refused artifact",
        f"static direct 15 0 {ordered} [] []",
        f"ordered direct 7 0 {ordered} [] []",
        f"staticPermuted direct 15 0 {alternate} [] []",
        f"permuted direct 7 0 {alternate} [] []",
        f"retry recovered 7 3 {ordered} [3] []",
        f"terminal stopped 5 3 {ordered[:2]} [3] []",
        f"stalePrior policy 5 0 {ordered[:2]} [] []",
        f"restart direct 7 0 {ordered} [] []",
        f"swap recovered 7 3 {alternate} [3] [{third}]",
        f"later exhausted 6 3 {alternate[:3]} [3] [{third}, {fourth}]",
        f"restartPermuted direct 7 0 {alternate} [] []",
    ], "rolling result, charge, refusal or recovery mismatch")
    stats = {"cases": len(lines) - 2, "static_direct": 2, "rolling_direct": 2,
             "restart_direct": 2, "offer_refusals": 2, "reference_refusals": 1,
             "reference_executions": 4, "recovered": 2, "stopped": 2, "exhausted": 1,
             "committed_before_exhaustion": alternate[:3],
             "committed_before_stop": ordered[:2], "extra_model_tokens": 0,
             "ordered": ordered, "permuted": alternate,
             "block_steps": {"static": 15, "rolling": 7, "retry": 13,
                             "terminal": 11, "stale_prior": 5, "swap": 13,
                             "later": 12, "restart_permuted": 7}}
    if timed:
        stats["check_and_replay_us"] = (perf_counter_ns() - start) // 1000
    return stats


def predicate_controls(lean):
    for style in FORMS:
        grammars = {request(style, k, short)[1] for k in CUTS for short in (False, True)}
        check(len(grammars) == 1, "answer-dependent grammar")
    good = source("compact", 7).encode()
    bad = [b"", b"\xff", b"a" * 49, good + b"\n", good + b"\0", good + END]
    check(all(payload(x + END) == "!" for x in bad), "invalid completion framing")
    check(payload(good) == "!" and payload(good + END) == good.decode(), "EOS framing")
    diag = b"prompt eval time = 1 ms / 8 tokens\nsamplers time = 1 ms / 11 tokens\n"
    check(token_counts(diag + b"n_remain: 47\nn_remain: 46\nn_remain: 45\n", LIMIT)
          == (8, 3), "predicate token accounting")
    check(token_counts(diag + b"n_remain: 47\nn_remain: 45\nn_remain: 45\n", LIMIT)
          == (8, None), "skipped token accounting")
    result = evaluate(lean, "explicit", propose(None, "explicit"))
    check(result["correct"] == len(CUTS), "explicit predicate failed")
    # Wrong intent at 7 and at -64. The latter gives the same seven result bits.
    rows = ["1:i32->bool:x<-63", "2:i32->bool:x<-23", "1:u32->bool:x<-1",
            "1:i32->bool:read()", "1:i32->bool:x<8", "1:i32->bool:x<12 ",
            "1:i32->bool:x<063"]
    result = evaluate(lean, "compact", (rows, Counter(), 0))
    check(result["wrong_intent"] == 2 and result["invalid"] == 5 and
          result["correct"] == 0 and result["fallback"] == 7 and
          result["seven_alerts_after_recovery"] == 4, "refusal or recovery failed")
    return len(rows)
