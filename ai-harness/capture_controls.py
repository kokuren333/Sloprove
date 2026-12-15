"""Fixed, offline completion doubles. Only synthetic bytes cross the pipes."""
from collections import Counter
import os
import sys
from time import sleep

from oracle import check
from predicate import CUTS, LIMIT, evaluate, payload, source
from proposer import END, STDERR_BYTES, STDOUT_BYTES, complete, token_counts

GOOD = source("compact", 7).encode()
DIAG = b"prompt eval time = 1 ms / 8 tokens\nsamplers time = 1 ms / 9 tokens\nn_remain: 47\n"


def emit(case):
    out, log = sys.stdout.buffer, sys.stderr.buffer
    row = GOOD
    if case in ("exact", "stdout_over"):
        row = b"x" * 48
    out.write(row + END[:-1])
    out.flush()
    # Keep stdout open while writing more than a typical pipe capacity.
    # The last diagnostic line and last framing byte must both survive.
    if case in ("exact", "fragment", "stderr_over"):
        log.write(b"\n" * (STDERR_BYTES - len(DIAG)))
    log.write(DIAG)
    log.flush()
    if case != "incomplete":
        out.write(END[-1:])
    if case in ("stdout_over", "trailing"):
        out.write(b"!")
    out.flush()
    if case == "stderr_over":
        log.write(b"!")
        log.flush()
    if case == "nonzero":
        sys.exit(3)
    if case == "closed_timeout":
        os.close(1)
        os.close(2)
    if case in ("open_timeout", "closed_timeout"):
        sleep(5)


def capture_controls(lean):
    def run(case):
        command = [sys.executable, "-B", "-S", __file__, case]
        return complete(command, "", LIMIT, timeout=0.5 if case.endswith("timeout") else 3)

    exact = b"x" * 48 + END
    check(len(exact) == STDOUT_BYTES == 65 and STDERR_BYTES == 655360, "capture limits")
    check(run("exact") == (exact, 8, 1, False), "exact limits or final diagnostics lost")
    check(run("fragment") == (GOOD + END, 8, 1, False), "fragmented completion lost")
    huge = b"9" * 5000
    check(token_counts(DIAG.replace(b"8", huge), LIMIT) == (None, None) and
          token_counts(DIAG.replace(b"9", huge), LIMIT) == (8, None), "oversize counters")

    failures = ("stdout_over", "stderr_over", "open_timeout", "closed_timeout", "nonzero")
    malformed = ("incomplete", "trailing")
    for case in failures + malformed:
        raw, inputs, outputs, error = run(case)
        if case in failures:
            check((raw, inputs, outputs, error) == (None, None, None, True),
                  f"partial completion survived {case}")
        else:
            check(not error and (inputs, outputs) == (8, 1), "framing fixture failed")
        rows = [source("compact", k) for k in CUTS]
        rows[CUTS.index(7)] = payload(raw)
        result = evaluate(lean, "compact", (rows, Counter(), 0))
        check(not result["seven_correct"] and result["seven_alerts_after_recovery"] == 4
              and result["invalid"] == result["fallback"] == result["rejected"] == 1,
              f"bad threshold seven recovery after {case}")
    return {"exact_and_fragmented": 2, "process_refusals": len(failures),
            "framing_refusals": len(malformed), "recovered": len(failures + malformed)}


if __name__ == "__main__":
    emit(sys.argv[1])
