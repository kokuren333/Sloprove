"""Build only the local, proof-selected guest. No arbitrary guest input."""
import ast
from contextlib import redirect_stdout
from itertools import accumulate
import os
from pathlib import Path
import re
import struct
import subprocess as sp
import tempfile
import sys

import max8_test
import stack_test
import wasm_test

os.chdir(Path(__file__).resolve().parents[1])


def run(*args, timeout=60):
    return sp.check_output(args, timeout=timeout, text=True, stdin=sp.DEVNULL)


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


BASE = 0x80000000
ENTRIES = ("original", "compact")
RET = bytes.fromhex("67800000")


def linked_symbols(elf):
    required = {"_start", *ENTRIES, "image_end", "bss_start", "bss_end", "stack_top"}
    syms = {}
    table = run("llvm-nm", "--defined-only", "--format=bsd", "--radix=x", elf)
    for row in table.splitlines():
        fields = row.split()
        if not fields or fields[-1] not in required:
            continue
        address, kind, name = fields
        check(name not in syms, f"duplicate symbol {name}")
        if name in ENTRIES or name == "_start":
            check(kind == "T", f"expected global text symbol {name}")
        syms[name] = int(address, 16)
    check(syms.keys() == required, "missing linked symbols")
    return syms


def linked_text(data, syms):
    """Check this linker script's single executable mapping in the QEMU input."""
    header = struct.Struct("<16sHHIQQQIHHHHHH")
    segment = struct.Struct("<IIQQQQQQ")
    check(len(data) >= header.size, "missing ELF header")
    ident, kind, machine, _, entry, table, _, _, _, size, count, *_ = header.unpack_from(data)
    check(ident.startswith(b"\x7fELF\x02\x01\x01") and kind == 2 and machine == 243,
          "expected little-endian RV64 executable")
    check(entry == syms["_start"] == BASE, "unexpected boot address")
    check(size == segment.size and table + size*count <= len(data), "invalid program headers")
    text = None
    end = BASE
    for i in range(count):
        kind, flags, offset, virtual, physical, stored, memory, _ = segment.unpack_from(
            data, table + i*size)
        if kind != 1:  # PT_LOAD
            continue
        check(virtual == physical and end <= physical and
              physical + memory <= syms["stack_top"], "unexpected load addresses")
        check(stored <= memory and offset + stored <= len(data), "invalid load extent")
        end = physical + memory
        if flags & 1:  # PF_X
            check(text is None and physical == BASE, "unexpected executable mapping")
            text = data[offset:offset+stored]
    check(text, "missing executable bytes")
    return text


def check_entries(data, image, syms, blocks):
    check(len(image) == syms["image_end"] - BASE, "flat image extent changed")
    text = linked_text(data, syms)
    for name, block in zip(ENTRIES, blocks):
        expected = block + RET
        check(image.count(expected) == 1, "linked block changed")
        start = syms[name] - BASE
        stop = start + len(expected)
        check(start % 4 == 0 and 0 <= start < stop <= len(image), f"invalid {name} address")
        check(image[start:stop] == expected, f"wrong bytes at {name}")
        check(text[start:stop] == expected, f"wrong ELF mapping at {name}")
    return text


def test_entry_binding(elf, image, syms, blocks):
    def refuse(data, symbols, reason):
        try:
            check_entries(data, image, symbols, blocks)
        except RuntimeError as error:
            if str(error) != reason:
                raise
        else:
            raise RuntimeError(f"missed binding error: {reason}")
        print("refused before boot:", reason)

    # Exchange only the ELF symbol names. Neither the code nor the
    # occurrence counts in the flat image may change. Never boot this file.
    swapped = elf.with_name("swapped.elf")
    flat = elf.with_name("swapped.bin")
    run("llvm-objcopy", "--redefine-sym=original=compact",
        "--redefine-sym=compact=original", elf, swapped)
    run("llvm-objcopy", "-O", "binary", swapped, flat)
    changed = linked_symbols(swapped)
    check(changed == dict(syms, original=syms["compact"], compact=syms["original"])
          and flat.read_bytes() == image, "invalid symbol swap fixture")
    refuse(swapped.read_bytes(), changed, "wrong bytes at original")

    # Hold the flat image and both labels fixed. Break just the compact
    # return in an in-memory copy of the ELF to exercise the load check.
    compact = blocks[1]
    broken = elf.read_bytes().replace(compact + RET, compact + bytes(4))
    refuse(broken, syms, "wrong ELF mapping at compact")


def check_probe(trace):
    match = re.findall(r"^probe pair=4 single=4 retired=([0-9]+)$", trace, re.M)
    check(len(match) == 1 and int(match[0]) > 0, "missing signed register probe")


def console_trace(cmd, cases, *, transitions=None, observe=None):
    data = "".join(keys for keys, _, _ in cases) + "q"
    trace = sp.check_output(cmd, input=data.encode("ascii"), timeout=12).decode()
    print(trace, end="")
    lines = trace.split("> ")
    check_probe(lines[0])
    check("PASS\n" in lines[0] and lines[-1] == "bye\n", "console did not exit")
    check(len(lines) == len(cases) + 2, "missing or extra command response")
    costs = check_replies(lines[1:-1], cases, transitions)
    if observe:
        observe(data, trace)
    return costs


def check_replies(lines, cases, transitions=None):
    check(len(lines) == len(cases), "unexpected reply count")
    costs = []
    for line, (keys, result, state) in zip(lines, cases):
        active, staged, undo = state
        if result is None:
            vetoes = int(keys in ("v", "V"))
            result = f"{keys} checksum=4320 vetoes={vetoes} low={12*active} commits=32"
        expected = f"{result} active={active} staged={staged} undo={undo}"
        reply, _, retired = line.rstrip("\n").partition(" retired=")
        if keys[0] == "l" and result != "refused":
            times = re.search(r" X12=(\d+) Z14=(\d+) U16=(\d+) trace=", reply)
            check(times, "missing lifecycle counters")
            edges = tuple(map(int, times.groups()))
            if keys[1].lower() in "wrn569s":
                check(min(edges) > 0 and sum(edges) < int(retired), "missing transition")
            else:
                check(edges == (0, 0, 0), "fixed policy changed the extension")
            if transitions is not None:
                transitions.append(edges)
            reply = reply[:times.start()] + " trace=" + reply[times.end():]
        check(reply == expected and retired.isdecimal() and int(retired) > 0,
              f"after {keys!r} expected {expected!r}, got {line!r}")
        costs.append(int(retired))
    return costs


def replay_monitor(cmd, observe=None):
    # Operator-owned script. No proposal text or inherited stdin on UART.
    disabled, restored = (0, 1, 1), (1, 1, 0)
    costs = console_trace(cmd, [
        ("a v1 COUNT_LT 7\n", "staged", (0, 1, 0)),
        ("+", "monitor on", (1, 1, 1)), ("-", "monitor off", disabled),
        ("a v1 COUNT_LT 6\n", "refused", disabled), ("!", "trial failed", disabled),
        ("r", "monitor on", restored), ("r", "refused", restored), ("f", None, restored),
    ], observe=observe)
    print("monitor replay controls", sum(costs[:-1]), "fixed", costs[-1], "total", sum(costs))


def test_replay_channels():
    # The suite has already built the Lean prerequisites. Each case runs
    # the launcher afresh, with stdin distinct from the proposal argument.
    def launch(policy=None, data=b"", mode="--replay"):
        env = os.environ.copy()
        env.pop("SLOPROVE_POLICY", None)
        if policy is not None:
            env["SLOPROVE_POLICY"] = policy
        return sp.run([sys.executable, "-B", "runtime/replay_test.py", mode],
                      env=env, input=data, capture_output=True, timeout=180)

    # Only an operator can insert an extra fixed run before the first undo.
    keys = b"a v1 COUNT_LT 7\n+-a v1 COUNT_LT 6\n!frrfq"
    for body in ("COUNT_LT 6", "COUNT_LT 7\n+fq"):
        refused = launch(body, keys)
        check(refused.returncode == 1 and not refused.stdout and
              b"policy refused" in refused.stderr and b"test stopped after emission" in refused.stderr,
              "expected policy refusal before guest build or boot")

    def accepted(*args):
        result = launch(*args)
        check(result.returncode == 0, result.stderr.decode(errors="replace"))
        check(result.stdout.count(b"test ELF sha256 ") == 1, "missing boot input")
        return result.stdout

    baseline = accepted()
    exact = accepted("COUNT_LT 7")
    check(baseline == exact, "explicit proposal changed the checked image or replay")
    check(exact == accepted("COUNT_LT 7", keys), "stdin changed the checked image or replay")
    guest, summary, _ = baseline.partition(b"monitor replay controls ")
    check(summary and guest.count(b"> ") == 9 and guest.endswith(b"> bye\n"),
          "expected eight replay commands and quit")
    console = accepted("COUNT_LT 7", keys, "--console")
    extra = re.search(rb"^> f checksum=4320 vetoes=0 low=0 commits=32 "
                      rb"active=0 staged=1 undo=1 retired=([1-9][0-9]*)\n", console, re.M)
    check(extra and console[:extra.start()] + console[extra.end():] == guest and
          console[:extra.start()].splitlines()[-1].startswith(b"> trial failed "),
          "operator run did not observe disabled state after refusal")
    print("replay channels passed, two refusals before build, matching ELF and replies,"
          " disabled fixed", int(extra[1]))


def test_scratch_refusal(cmd, observe):
    # Only this build expects a wrong upper word on re-enable. Check both
    # the reported state and actual publications before and after undo.
    disabled, restored = (0, 1, 1), (1, 1, 0)
    costs = console_trace(cmd, [
        ("a v1 COUNT_LT 7\n", "staged", (0, 1, 0)),
        ("+", "monitor on", (1, 1, 1)), ("-", "monitor off", disabled),
        ("+", "trial failed", disabled), ("f", None, disabled),
        ("r", "monitor on", restored), ("r", "refused", restored), ("f", None, restored),
    ], observe=observe)
    print("scratch refusal", costs[3], "restore", costs[5], "total", sum(costs))


def test_console(cmd):
    empty, ready = (0, 0, 0), (0, 1, 0)
    enabled, disabled, restored = (1, 1, 1), (0, 1, 1), (1, 1, 0)
    add = "a v1 COUNT_LT 7\n"
    wrong = "a v1 COUNT_LT 6\n"
    controls = [
        ("?", "unknown", empty), ("+", "refused", empty), ("r", "refused", empty),
        (wrong, "refused", empty), ("a v2 COUNT_LT 7\n", "refused", empty),
        ("a v1 COUNT_LE 7\n", "refused", empty), ("a v1 COUNT_LT\n", "refused", empty),
        (add[:-1] + "\0\n", "refused", empty),
        (add[:-1] + "x"*256 + "+hq\n", "refused", empty),
        ("b", None, empty), (add.replace("\n", "\r"), "staged", ready),
        ("+", "monitor on", enabled), ("+", "refused", enabled), ("h", None, enabled),
        ("-", "monitor off", disabled), ("-", "refused", disabled), ("v", None, disabled),
        (wrong, "refused", disabled),
        ("r", "monitor on", restored), ("r", "refused", restored),
        ("-", "monitor off", disabled), ("+", "monitor on", enabled),
        ("r", "monitor off", ready), ("h", None, ready),
    ]
    costs = console_trace(cmd, controls)
    by_case = dict(zip(controls, costs))
    check(by_case["h", None, enabled] < by_case["b", None, empty], "console cost regression")

    # Replay the same work from cold boot, including a failed probe with
    # an undo point, reuse after rejection, and a veto in the alert window.
    totals = []
    for run_key, retry_key in (("h", "v"), ("f", "V")):
        cases = [
            (run_key, None, empty), (add, "staged", ready), (run_key, None, ready),
            ("+", "monitor on", enabled), (run_key, None, enabled),
            ("-", "monitor off", disabled), (run_key, None, disabled),
            ("!", "trial failed", disabled), (run_key, None, disabled),
            ("r", "monitor on", restored), (run_key, None, restored),
            (wrong, "refused", restored), (run_key, None, restored),
            (retry_key, None, restored), (run_key, None, restored),
        ]
        costs = console_trace(cmd, cases)
        overhead = sum(cost for (_, result, _), cost in zip(cases, costs) if result is not None)
        totals.append(sum(costs))
        print(run_key, "lifecycle controls", overhead, "total", totals[-1])
    print("adaptive minus fixed", totals[0] - totals[1])


def queue_result(key, counts, active, monitored, *, fault="-", lifecycle=False):
    fixed = {"1": 1, "2": 2, "4": 4, "J": 1, "K": 2, "L": 4}.get(key)
    if fixed is None and not active:
        fixed = 1
    retry = "P" if key in "WJKL" else fault
    trace, dispatches, switches, peak, at_limit, low = queue_schedule(
        counts, fixed, monitored, lifecycle)
    return (f"{key} trace={''.join(trace)} dispatches={dispatches} switches={switches}"
            f" gap={peak} at_limit={at_limit} retries={int(retry != '-')} retried={retry}"
            f" low={low} commits=32")


def queue_schedule(counts, fixed, monitored, lifecycle):
    """Predict each publication from release times and per-job FIFO order."""
    releases = [[0]*8 + [12]*8, [5]*4 + [12]*8 + [28]*4]
    done = [0, 0]
    waits = [0, 0]
    trace = []
    remaining = switches = dispatches = peak = at_limit = low = 0
    job = 0
    for t in range(32):
        depth = [sum(start <= t for start in times) - n
                 for times, n in zip(releases, done)]
        tag = 0
        if not remaining or not depth[job] or waits[1-job] == 2 or (lifecycle and t == 12):
            if t and depth[1-job]:
                job = 1-job
                switches += 1
            tag = remaining = fixed or (4, 1, 2)[min(2, depth[1-job])]
            dispatches += 1
        if lifecycle and t in (12, 14, 16):
            cursors = {12: [8, 4], 14: [10, 4], 16: [10, 6]}
            check(tag == 4 and done == cursors[t], "wrong lifecycle boundary")
        check(depth[job] > 0, "service before release")
        at_limit += waits[job] == 2
        waits[job] = 0
        if depth[1-job]:
            waits[1-job] += 1
        peak = max(peak, *waits)
        i = done[job]
        batch = chr(ord("Aa"[job]) + i)
        trace.append(f"{tag}{batch}{counts[job][i]}")
        low += monitored and i >= 10
        done[job] += 1
        remaining -= 1
    check(done == [16, 16] and peak <= 2, "invalid scheduling oracle")
    return trace, dispatches, switches, peak, at_limit, low


def test_queues(cmd, counts):
    empty, ready = (0, 0, 0), (0, 1, 0)
    enabled, disabled, restored = (1, 1, 1), (0, 1, 1), (1, 1, 0)
    add = "s v1 FAIR 2\n"
    monitor = [("a v1 COUNT_LT 7\n", "staged", ready), ("+", "monitor on", enabled)]

    def work(key, state, monitored=True):
        return key, queue_result(key, counts, state[0], monitored), state

    console_trace(cmd, [
        ("E", "refused", empty), ("R", "refused", empty),
        ("s v2 FAIR 2\n", "refused", empty), ("s v1 FAIR 3\n", "refused", empty),
        ("s v1 FAIR 2\0\n", "refused", empty),
        (add[:-1] + "x"*256 + "Ewq\n", "refused", empty),
        work("w", empty, False), (add[:-1] + "\r", "staged", ready),
        work("w", ready, False), ("E", "scheduler on", enabled),
        ("E", "refused", enabled), work("W", enabled, False),
        *monitor, work("w", enabled), ("D", "scheduler off", disabled),
        ("D", "refused", disabled), work("w", disabled),
        ("T", "trial failed", disabled), work("W", disabled),
        ("s v1 FAIR 1\n", "refused", disabled), ("R", "scheduler on", restored),
        work("w", restored), ("R", "refused", restored),
        ("D", "scheduler off", disabled), ("E", "scheduler on", enabled),
        ("R", "scheduler off", ready), work("w", ready), ("h", None, enabled),
    ])

    # Fixed controls pay for the same monitor but require no scheduler setup.
    totals = {}
    for normal, fault in (("1", "J"), ("2", "K"), ("4", "L"), ("w", "W")):
        setup = monitor.copy()
        state = empty
        if normal == "w":
            setup += [(add, "staged", ready), ("E", "scheduler on", enabled)]
            state = enabled
        costs = console_trace(cmd, setup + [work(k, state) for k in (normal, fault, normal)])
        check(costs[-3] == costs[-1], "queue cost changed on reuse")
        totals[normal] = sum(costs)
        print(normal, "setup", sum(costs[:-3]), "runs", costs[-3:], "total", totals[normal])
    best = min("124", key=totals.get)
    print("best fixed quantum", best, "adaptive minus fixed", totals["w"] - totals[best])


FIXED = "fabiek"
ADAPTIVE = "wrn"
# Keep the original P fault keys, including the refusal at 7.
DIGITS = dict(zip("012345689", "fabiewrkn"))


def window_starts(profile):
    dense = list(range(16))
    gaps = list(range(0, 32, 2))
    isolated = [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17]
    paired = [0, 1, 2, 4] + list(range(6, 18))
    return {
        "d": [dense, dense], "g": [gaps, gaps], "m": [dense, gaps],
        "p": [dense[:9] + list(range(10, 23, 2)), gaps[:9] + list(range(17, 24))],
        "t": [isolated, isolated], "u": [paired, paired],
        "j": [[0, 3, 6, 9, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30],
              [0, 2, 4, 6, 8, 10, 12, 14, 15, 16, 17, 18, 21, 24, 27, 30]],
    }["p" if profile == "l" else profile]


def excess_steps(profile):
    return tuple(sum(b-a-1 for a, b in zip(row, row[1:])) for row in window_starts(profile))


FINAL = {**DIGITS, "x": "o", "h": "v", "z": "y"}
FINAL_KEY = {mode: key for key, mode in FINAL.items()}


def rolling_result(keys, counts, state, monitored=True, *, prior=None, final_window="P"):
    """Select full Lean sums by absolute start. Predict slide attempts
    separately from counts, including the rejected attempt at H, P or p."""
    starts = window_starts(keys[0])
    lifecycle = keys[0] == "l"
    final = keys[1] in FINAL
    mode = FINAL[keys[1]] if final else keys[1].lower()
    fault = final_window if final else "H" if keys[1].isupper() else "-"
    if keys == "ls":
        mode, fault = "n", "C"
    slides, doubles, expected = [], [], []
    for job, offsets in enumerate(starts):
        check(len(offsets) == 16, "bad workload")
        expected.append([counts[job][i] for i in offsets])
        strides = [0] + [b-a for a, b in zip(offsets, offsets[1:])]
        limit = 2 if mode in "erknovy" else 1
        hits = [i for i in range(1, 16) if strides[i] <= limit]
        if mode == "y":
            check(state[0] and not lifecycle and prior is not None, "missing learning history")
            if prior[job] > 11:
                hits = []
        elif mode in ADAPTIVE and state[0]:
            # A pair of unsupported strides suppresses reuse through
            # the next seed. Derive intervals from the input alone.
            # A has published eight, B four at disable. Each completes
            # two more while off. The next enabled interval starts cold.
            off = (8, 4)[job]
            intervals = [(0, off), (off + 2, 16)] if lifecycle else [(0, 16)]
            eligible = []
            for start, stop in intervals:
                seed = start
                for i in range(start + 1, stop):
                    if i >= seed + 2 and min(strides[i-1:i+1]) > limit:
                        seed = 8 if i < 8 else 16
                    if i > seed and i in hits:
                        eligible.append(i)
            hits = eligible
        elif mode not in ("i", "e", "k", "ab"[job], "ov"[job]):
            hits = []
        slides.append(sum(1 << i for i in hits if strides[i] == 1))
        doubles.append(sum(1 << i for i in hits if strides[i] == 2))
    trace = queue_result("4", expected, False, monitored, fault=fault, lifecycle=lifecycle)
    observed = " excess=%d,%d" % excess_steps(keys[0]) if mode == "y" else ""
    return (keys, f"{keys} slides={slides[0]},{slides[1]}"
            f" doubles={doubles[0]},{doubles[1]}{observed}{trace[1:]}", state)


def retry_setup(enable_roll):
    ready, on = (0, 1, 0), (1, 1, 1)
    cases = [("a v1 COUNT_LT 7\n", "staged", ready), ("+", "monitor on", on)]
    if enable_roll:
        cases += [("c v1 ROLL 8\n", "staged", ready), ("C", "rolling on", on)]
    return cases


def retry_cases(counts, fault, final_window):
    # g4 retains the original ROLL-enabled control. The matched fixed
    # comparison me p4 needs only the monitor and never teaches.
    enable = fault != "p4"
    state = (1, 1, 1) if enable else (0, 0, 0)
    cases = retry_setup(enable)
    prior = (0, 0)
    if fault == "pz":
        cases.append(rolling_result("my", counts, state, prior=prior))
        prior = excess_steps("m")
    elif fault == "p4":
        cases.append(rolling_result("me", counts, state))
    return cases + [rolling_result(fault, counts, state, prior=prior, final_window=final_window)]


def check_retry_record(record, expected, buffer):
    state, _, tail = record.partition(" retired ")
    retired, _, log = tail.partition(" log ")
    check(state == expected and retired.isdecimal() and int(retired) > 0,
          f"unexpected retry or committed state: {state!r}")
    check(log == buffer + "\nFAIL\n",
          "expected exact committed prefix, untouched log tail and terminal failure")
    return int(retired)


def test_bad_retry(cmd, counts, fault, observe, final_window):
    cases = retry_cases(counts, fault, final_window)
    keys = "".join(case[0] for case in cases) + "q"
    result = sp.run(cmd, input=keys.encode("ascii"), stdout=sp.PIPE, timeout=12)
    output = result.stdout.decode("ascii")
    print(output.replace("\0", "."), end="")
    lines = output.split("> ")
    check(result.returncode == 1 and len(lines) == len(cases)+1 and "PASS\n" in lines[0],
          f"expected guest failure during {fault}, before quit")
    check_probe(lines[0])
    setup = check_replies(lines[1:-1], cases[:-1])

    # Independent release schedule and Lean full sums, excluding the failed window.
    def select(starts):
        return [[row[i] for i in offsets] for row, offsets in zip(counts, starts)]

    starts = window_starts(fault[0])
    windows = select(starts)
    trace = queue_schedule(windows, 4, True, False)[0]
    prefix = trace[:next(i for i, triple in enumerate(trace) if triple[1] == final_window)]
    done = [sum(t[1].isupper() for t in prefix), sum(t[1].islower() for t in prefix)]
    check(done == {"P": [15, 12], "p": [16, 15]}[final_window],
          f"unexpected scheduling prefix at {final_window}")
    low = sum(max(0, n-10) for n in done)
    value = windows["Pp".index(final_window)][-1]
    prior = excess_steps("m") if fault == "pz" else (0, 0)
    old_log = "\0" * 97
    if fault in ("pz", "p4"):
        training = queue_schedule(select(window_starts("m")), 4, True, False)[0]
        old_log = "".join(training) + "\0"
    expected = (f"retry {final_window} 1 {value} {value^1} {value} {value^2} {value}"
                f" commits {len(prefix)} {low} excess {prior[0]} {prior[1]}")
    for offsets, row, n, score in zip(starts, windows, done, prior):
        # Cursor, previous start + 1, count, resume, gap, bits, slides, doubles.
        if score > 11:
            expected += f" job {n} 0 0 16 0 0 0 0"
            continue
        masks = [sum(1 << i for i in range(1, n) if offsets[i]-offsets[i-1] == stride)
                 for stride in (1, 2)]
        expected += f" job {n} {offsets[n-1]+1} {row[n-1]} 0 0 0 {masks[0]} {masks[1]}"
    committed = "".join(prefix)
    buffer = committed + old_log[len(committed):]
    record = lines[-1]
    retired = check_retry_record(record, expected, buffer)
    observe(keys, output, result.returncode)
    print(fault, final_window, "double failure prior costs", setup, "through mismatch", retired,
          "commits", len(prefix), "credit", [16-n for n in done], "low", low, "scores", prior)

    if fault == "pz":
        # A partial score update and even a correct count written too early
        # must be distinguishable from the state at terminal refusal.
        a, b = excess_steps("p")
        edits = [(f" excess {prior[0]} {prior[1]} ", f" excess {x} {y} ")
                 for x, y in ((a, prior[1]), (prior[0], b), (a, b))]
        edits.append((buffer, committed + trace[len(prefix)] + buffer[len(committed)+3:]))
        if final_window == "p":
            # Detect loss of A's completed P, either missing flip, an
            # extra monitor event and a changed final NUL independently.
            check(prefix[27][1] == "P" and buffer[-4:] == "0p3\0" and trace[-1] == "0p6",
                  "B fixture needs distinct old and pending final records")
            edits += [(prefix[27], training[27]),
                      ("retry p 1 6 7", "retry p 1 6 6"),
                      (" 6 4 6 commits", " 6 6 6 commits"),
                      (" commits 31 11 ", " commits 31 12 "),
                      (buffer, buffer[:-1] + "x")]
        for old, new in edits:
            check(old != new and record.count(old) == 1, "invalid refusal fixture")
            try:
                check_retry_record(record.replace(old, new), expected, buffer)
            except RuntimeError:
                continue
            raise RuntimeError("accepted changed learning or early publication")
        print("refused", len(edits), "edited pz records at", final_window)


def compare_retry_costs(cmd, counts, learned, observe, final_window):
    # Same two workloads, monitor and final error. A fixed plan skips ROLL setup.
    monitor = retry_setup(False)
    fixed = {}
    for mode in FIXED + "ov":
        keys = ["m" + mode, "p" + FINAL_KEY[mode]]
        cases = [rolling_result(key, counts, (0, 0, 0), final_window=final_window) for key in keys]
        costs = console_trace(cmd, monitor + cases, observe=observe if mode == "e" else None)
        fixed[mode] = costs
        print("mixed then phases", keys, costs[2:], "setup", sum(costs[:2]),
              "total", sum(costs))
    best = min(fixed, key=lambda m: sum(fixed[m]))
    print("my pz at", final_window, "minus best fixed", best, sum(learned) - sum(fixed[best]))

    # Isolate the recovery charge with clean cold controls for both.
    for mode, faulted in (("e", fixed["e"]), ("y", learned)):
        learning = mode == "y"
        state = (1, 1, 1) if learning else (0, 0, 0)
        clean = console_trace(cmd, retry_setup(learning) + [
            rolling_result("m" + mode, counts, state, prior=(0, 0)),
            rolling_result("p" + mode, counts, state, prior=excess_steps("m")),
        ])
        check(clean[:-1] == faulted[:-1], "changed setup or first replay")
        print("clean p" + mode, clean[-1], "total", sum(clean),
              final_window, "error extra", faulted[-1] - clean[-1])


def test_rolling(cmd, counts, observe):
    empty, ready = (0, 0, 0), (0, 1, 0)
    enabled, disabled, restored = (1, 1, 1), (0, 1, 1), (1, 1, 0)
    add = "c v1 ROLL 8\n"
    monitor = [("a v1 COUNT_LT 7\n", "staged", ready), ("+", "monitor on", enabled)]
    activate = [(add, "staged", ready), ("C", "rolling on", enabled)]

    def work(keys, state, monitored=True):
        return rolling_result(keys, counts, state, monitored)

    console_trace(cmd, [
        ("C", "refused", empty), ("U", "refused", empty), ("d?", "refused", empty),
        ("g7", "refused", empty), ("jQ", "refused", empty), work("gr", empty, False),
        ("c v1 ROLL 7\n", "refused", empty), ("c v2 ROLL 8\n", "refused", empty),
        ("c v1 ROLL 8\0\n", "refused", empty),
        (add[:-1] + "x"*256 + "Cdwq\n", "refused", empty),
        (add[:-1] + "\r", "staged", ready), work("dw", ready, False),
        ("C", "rolling on", enabled), ("C", "refused", enabled),
        work("dW", enabled, False), *monitor,
        ("s v1 FAIR 2\n", "staged", ready), ("E", "scheduler on", enabled),
        work("dw", enabled), work("g6", enabled), ("X", "rolling off", disabled),
        ("X", "refused", disabled), ("Z", "trial failed", disabled),
        work("dw", disabled), work("g6", disabled), ("c v1 ROLL 9\n", "refused", disabled),
        ("U", "rolling on", restored), work("dw", restored), work("g6", restored),
        work("jr", restored),
        ("U", "refused", restored), ("w", queue_result("w", counts, True, True), enabled),
        ("X", "rolling off", disabled), ("C", "rolling on", enabled),
        ("U", "rolling off", ready), work("dw", ready), ("h", None, enabled),
    ])

    # Each plan gets a cold boot, the same monitor and fixed quantum four.
    # Only adaptive plans pay for staging, validation and activation.
    profiles = "dgmptu"
    totals = {}
    phases = {}
    final_totals = {}
    for digit, mode in DIGITS.items():
        setup = monitor + (activate if mode in ADAPTIVE else [])
        state = enabled if mode in ADAPTIVE else empty
        cases = [work(profile + key, state) for profile in profiles
                 for key in (mode, mode.upper(), mode)]
        costs = console_trace(cmd, setup + cases)
        init = sum(costs[:len(setup)])
        totals[mode] = sum(costs)
        print("rolling", mode, "setup", init, "total", totals[mode])
        for i, profile in enumerate(profiles):
            start = len(setup) + 3*i
            runs = costs[start:start+3]
            check(runs[0] == runs[2], "rolling cost changed on reuse")
            print("profile", profile, mode, "runs", runs, "with setup", init + sum(runs))

        # Independent boot. Observe every prefix of a longer run with
        # two reversals of stride per replay across the two queues.
        repeated = [work("p" + (mode.upper() if i == 7 else mode), state)
                    for i in range(16)]
        costs = console_trace(cmd, setup + repeated)
        check(sum(costs[:len(setup)]) == init, "unstable activation cost")
        phases[mode] = list(accumulate(costs))[len(setup):]
        print("phase cumulative", mode, phases[mode])

        # Separate cold replay. P spends the final A credit under the
        # monitor. Include jumps beyond the enhanced plan's reuse limit.
        cases = [work(profile + key, state) for profile in profiles + "j"
                 for key in (mode, digit, mode)]
        costs = console_trace(cmd, setup + cases)
        check(sum(costs[:len(setup)]) == init, "unstable activation cost")
        final_totals[mode] = sum(costs)
        for i, profile in enumerate(profiles + "j"):
            start = len(setup) + 3*i
            runs = costs[start:start+3]
            check(runs[0] == runs[2], "cost changed after final retry")
            print("final credit", profile, mode, "runs", runs)
        print("final total", mode, final_totals[mode])
    for mode in ADAPTIVE:
        for label, costs in (("rolling", totals), ("final", final_totals)):
            best = min(FIXED, key=costs.get)
            print(label, "best fixed", best, mode, "minus fixed", costs[mode] - costs[best])
        margins = [phases[mode][i] - min(phases[m][i] for m in FIXED) for i in range(16)]
        print("phase", mode, "minus best fixed", margins)

    # Only an enabled option can start the scripted transitions. Check
    # undo depth and independence from the monitor and scheduler slots.
    console_trace(cmd, [
        ("l6", "refused", empty), activate[0], ("lw", "refused", ready),
        activate[1], ("l?", "refused", enabled), work("le", enabled, False),
        ("X", "rolling off", disabled), ("lr", "refused", disabled),
        ("U", "rolling on", restored), work("lR", restored, False),
        ("U", "refused", restored), *monitor,
        ("s v1 FAIR 2\n", "staged", ready), ("E", "scheduler on", enabled),
        work("l6", restored), work("pr", restored), ("U", "refused", restored),
        ("w", queue_result("w", counts, True, True), enabled), ("h", None, enabled),
    ])

    # A stale byte before C retains population seven. Its successor
    # has the right count too. A count-only guard misses the error.
    console_trace(cmd, [
        ("ls", "refused", empty), ("l9", "refused", empty), work("g9", empty, False),
        work("g8", empty, False), *monitor, *activate, ("ps", "refused", enabled),
        ("lS", "refused", enabled), work("ls", restored), ("U", "refused", restored),
        work("l9", restored), work("lN", restored), work("lk", restored),
        ("X", "rolling off", disabled), ("ls", "refused", disabled),
        ("ln", "refused", disabled), work("gn", disabled),
        ("U", "rolling on", restored), work("jn", restored), work("ls", restored),
    ])

    # Same changing starts, forced yield and final-credit fault. Also
    # compare with uninterrupted static plans on those starts.
    lifecycle, uninterrupted = {}, {}
    for digit, mode in DIGITS.items():
        adaptive = mode in ADAPTIVE
        setup = monitor + (activate if adaptive else [])
        state = restored if adaptive else empty
        keys = (mode, digit, mode)
        edges = []
        costs = console_trace(cmd, setup + [work("l" + k, state) for k in keys],
                              transitions=edges, observe=observe if mode in "er" else None)
        check(costs[-3] == costs[-1] and edges[0] == edges[1] == edges[2],
              "unstable lifecycle replay")
        lifecycle[mode] = sum(costs)
        print("lifecycle", mode, "setup", sum(costs[:-3]), "runs", costs[-3:],
              "transitions per run", edges[0], "total", lifecycle[mode])
        if not adaptive:
            costs = console_trace(cmd, setup + [work("p" + k, state) for k in keys])
            uninterrupted[mode] = sum(costs)
            print("uninterrupted", mode, "runs", costs[-3:], "total", uninterrupted[mode])
    for label, group in (("yield", lifecycle), ("uninterrupted", uninterrupted)):
        best = min(FIXED, key=group.get)
        print(label, "best fixed", best, "lifecycle w,r,n minus fixed",
              [lifecycle[m] - group[best] for m in ADAPTIVE])

    # Prior observations are explicit here. Fixed work, refusals and
    # restaging must not teach. A real change, even inside l6, clears both.
    def learned(keys, prior, state=enabled):
        return rolling_result(keys, counts, state, prior=prior)

    cold, mixed, sparse = (0, 0), (0, 15), (15, 15)
    console_trace(cmd, [
        ("dy", "refused", empty), *monitor, activate[0], ("gz", "refused", ready),
        activate[1], learned("my", cold), work("ge", enabled), ("C", "refused", enabled),
        ("ly", "refused", enabled), ("lz", "refused", enabled), (add, "staged", enabled),
        work("gO", enabled), work("gV", enabled), ("dZ", "refused", enabled),
        learned("pY", mixed), learned("gz", (7, 8)), learned("dz", sparse),
        learned("gy", cold), ("X", "rolling off", disabled), ("dy", "refused", disabled),
        ("Z", "trial failed", disabled), ("U", "rolling on", restored),
        learned("gy", cold, restored), ("U", "refused", restored),
        work("l6", restored), learned("jy", cold, restored), learned("my", sparse, restored),
        ("X", "rolling off", disabled), activate[1], learned("dy", cold),
        ("U", "rolling off", ready), ("dY", "refused", ready),
        activate[1], learned("dy", cold),
    ])

    # First compare equal phases. Then hold doubles for longer to test
    # amortization and retain the return to dense work in the comparison.
    for lengths in ((4, 4, 4, 4), (16, 16, 64, 16)):
        profiles = "".join(p*n for p, n in zip("djgd", lengths))
        reset = sum(lengths[:2])
        retry = sum(lengths[:3]) - 1
        totals = {}
        fixed = FIXED + "ov"
        for mode in fixed + "y":
            learning = mode == "y"
            state = enabled if learning else empty
            cases = monitor + (activate if learning else [])
            ends = []
            prior = cold
            for i, profile in enumerate(profiles):
                if learning and i == reset:
                    cases += [("X", "rolling off", disabled), ("Z", "trial failed", disabled),
                              ("U", "rolling on", restored)]
                    state, prior = restored, cold
                key = FINAL_KEY[mode] if i == retry else mode
                cases.append(rolling_result(profile + key, counts, state, prior=prior))
                prior = excess_steps(profile)
                ends.append(len(cases)-1)
            costs = console_trace(cmd, cases)
            cumulative = list(accumulate(costs))
            totals[mode] = [cumulative[i] for i in ends]
            print("learning series", lengths, mode, "setup", sum(costs[:ends[0]]),
                  "reset", costs[ends[reset-1]+1:ends[reset]], "total", cumulative[-1])
        # Each competitor has run the entire prefix with one policy.
        # A crossover must remain strictly ahead through the final d.
        best = [min(fixed, key=lambda m: totals[m][i]) for i in range(len(profiles))]
        margins = [cost - totals[m][i] for i, (cost, m) in enumerate(zip(totals["y"], best))]
        last_loss = max((i for i, delta in enumerate(margins) if delta >= 0), default=-1)
        sustained = last_loss+2 if last_loss+1 < len(profiles) else None
        print("learning prefixes", lengths, "".join(best), "minus best fixed", margins,
              "first sustained win", sustained)


def test(policy, mode):
    console = mode not in ("small", "--max8")
    if not (0 < len(policy) <= 32 and policy.isascii() and policy.startswith("COUNT_LT ")):
        raise SystemExit("invalid phrasing")
    modules = ("AxiomProofs.RecompileRV64", "AxiomLang.Surface")
    if any(not (Path(".lake/build/lib/lean") / (m.replace(".", "/") + ".olean")).exists()
           for m in modules):
        run("lake", "build", *modules, timeout=480)
    try:
        report = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "runtime/Emit.lean", policy)
    except sp.CalledProcessError as error:
        # Preserve Lean diagnostics without echoing proposal arguments.
        raise SystemExit(error.output or "monitor emission refused") from None
    m = re.fullmatch(r"BLOCKS (\[.+\]) (\[.+\])\s*", report)
    check(m, report)
    blocks = [bytes(ast.literal_eval(group)) for group in m.groups()]
    check(blocks == [bytes.fromhex("930570003325b500"), bytes.fromhex("13257500")], "unexpected plan")
    counts = None
    if console:
        oracle = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "runtime/Schedule.lean")
        counts = [ast.literal_eval(line) for line in oracle.splitlines()]
        check(len(counts) == 2 and all(len(row) == 31 and all(0 <= x <= 8 for x in row)
                                      for row in counts), "invalid window counts")
    if mode == "--max8":
        return test_max8(blocks)
    build_and_boot(blocks, counts, mode)
    if mode == "suite":
        build_and_boot(blocks, counts, "retry_b")
        build_and_boot(blocks, counts, "bad_scratch")
        test_max8(blocks)


def test_max8(blocks):
    host = max8_test.host()
    guest = build_and_boot(blocks, None, "--max8")
    for local, remote in zip(host, guest, strict=True):
        check(all(local.get(k) == remote.get(k) for k in
                  ("split", "profile", "variant", "inputs", "events", "maxima",
                   "starts", "initial_stream", "edit", "rightmost", "paths",
                   "cached_winners", "next_cache", "origins", "base", "end_exclusive",
                   "control_omits_step", "rejection_sentinel")),
              "max8 host and guest disagree")
    print("max8 passed", len(host), "host and", len(guest), "guest records")
    for row in guest:
        if row["variant"] == "causal" and row["status"] == "measured":
            print(row["split"], row["profile"], row["best_fixed"], row["metrics"])
    return host + guest


def build_and_boot(blocks, counts, mode):
    max8 = mode == "--max8"
    console = mode != "small" and not max8
    final_window = "p" if mode in ("retry_b", "bad_retry_b") else "P"
    faults = ("p4", "pz") if final_window == "p" else ("g4", "pz")
    bad_retry = mode in ("bad_retry", "bad_retry_b")
    with tempfile.TemporaryDirectory(dir="runtime") as tmp:
        base = Path(tmp)
        asm, elf, flat = [base / s for s in ("ops.S", "guest.elf", "image.bin")]
        asm.write_text(".text\n" + "".join(
            f".balign 4\n.globl {name}\n{name}:\n.byte " +
            ",".join(map(str, block)) + "\nret\n"
            for name, block in zip(ENTRIES, blocks)))
        objs = []
        driver = "runtime/max8_replay.c" if max8 else "runtime/kernel.c"
        for src in ("runtime/boot.S", driver, "runtime/probe.S", asm):
            obj = base / (Path(src).stem + ".o")
            run(os.environ.get("RVCC","clang-21"), "--target=riscv64-unknown-elf",
                "-march=rv64im_zicsr", "-mabi=lp64", "-mcmodel=medany", "-mno-relax",
                *(["-DCONSOLE"] if console else []),
                *(["-Dkernel=max8_boot"] if max8 and src == "runtime/boot.S" else []),
                *(["-DMAX8_GUEST"] if max8 and src == driver else []),
                *(["-DTEST_BAD_SCRATCH"] if mode == "bad_scratch" else []),
                *(["-DTEST_BAD_RETRY"] if bad_retry else []),
                *(["-DTEST_FAULT_B"] if final_window == "p" else []),
                "-Os", "-ffreestanding", "-fno-builtin", "-fno-stack-protector",
                "-Wall", "-Wextra", "-Werror", "-c", src, "-o", obj)
            objs.append(obj)
        run("ld.lld", "-m", "elf64lriscv", "--no-relax", "-T", "runtime/image.ld", *objs, "-o", elf)
        run("llvm-objcopy", "-O", "binary", elf, flat)
        image = flat.read_bytes()
        syms = linked_symbols(elf)
        if mode in ("small", "suite", "--max8"):
            test_entry_binding(elf, image, syms, blocks)
        text = check_entries(elf.read_bytes(), image, syms, blocks)
        print("checked v1 COUNT_LT 7", *(f"{name}={syms[name]:#x}" for name in ENTRIES))
        print("BSS", syms["bss_end"]-syms["bss_start"], "stack reservation",
              syms["stack_top"]-syms["bss_end"], "alignment", syms["bss_start"]-syms["image_end"],
              flush=True)
        cmd = ["qemu-system-riscv64", "-machine", "virt", "-bios", "none",
               "-accel", "tcg", "-icount", "shift=0,sleep=off", "-smp", "1",
               "-m", "32M", "-nodefaults", "-display", "none", "-monitor", "none",
               "-serial", "stdio", "-nic", "none", "-kernel", elf]

        def observe(keys, output, status=0):
            stack_test.observe(cmd, syms, text, keys, output, status)

        if mode == "--console":
            sp.run(cmd, check=True)
            return
        if mode == "bad_scratch":
            test_scratch_refusal(cmd, observe)
            return
        if bad_retry:
            for fault in faults:
                test_bad_retry(cmd, counts, fault, observe, final_window)
            return
        if mode in ("suite", "--replay"):
            replay_monitor(cmd, observe if mode == "suite" else None)
            if mode == "--replay":
                return
            test_console(cmd)
            test_queues(cmd, [row[:16] for row in counts])
            test_rolling(cmd, counts, observe)
        if console:
            controls = {fault: retry_cases(counts, fault, final_window) for fault in faults}
            before = {key: console_trace(cmd, cases, observe=observe if key != "p4" else None)
                      for key, cases in controls.items()}
            build_and_boot(blocks, counts, "bad_retry_b" if final_window == "p" else "bad_retry")
            for key, cases in controls.items():
                costs = console_trace(cmd, cases)
                check(costs == before[key], "cold recovery costs changed")
                n = 2 if key == "p4" else 4
                print(key, final_window, "cold controls", sum(costs[:n]),
                      "work", costs[n:], "total", sum(costs))
            compare_retry_costs(cmd, counts, before["pz"], observe, final_window)
            return
        previous = None
        for _ in range(2):
            trace = run(*cmd, timeout=12)
            print(trace, end="")
            check_probe(trace)
            check("checksum=4320" in trace and trace.endswith("PASS\n"), "guest failed")
            base_cost, hot = map(int, re.search(r"base=(\d+) hot=(\d+)", trace).groups())
            check(0 < hot < base_cost, "no net guest instruction gain")
            if max8:
                check(previous is None or previous == trace, "max8 cold replay changed")
                previous = trace
        if max8:
            body, marker, _ = trace.partition("Sloprove OS / RV64\n")
            check(marker and len(trace) <= 8192, "invalid max8 boot record")
            reserved = syms["stack_top"] - BASE
            check(reserved <= 16384 and syms["stack_top"] - syms["bss_end"] == 4096 and
                  f"image={len(image)} reserved={reserved}\n" in trace, "max8 reservation")
            return max8_test.reports(body, image_bytes=len(image), reserved_bytes=reserved)
        observe("", trace)
        print("image bytes", len(image))


if __name__ == "__main__":
    # Give Lean the bounded body as one argument. Do not pass the
    # proposal environment variable on to the build tools or emulator.
    policy = os.environ.pop("SLOPROVE_POLICY", "COUNT_LT 7")
    if sys.argv[1:] == ["--wasm"]:
        wasm_test.run()
    elif sys.argv[1:] == ["--max8"]:
        with redirect_stdout(sys.stderr):
            rows = test(policy, "--max8")
        max8_test.publish(rows)
    elif sys.argv[1:] in (["--console"], ["--replay"]):
        test(policy, sys.argv[1])
    elif not sys.argv[1:]:
        wasm_test.run()
        stack_test.test_observer()
        test(policy, "small")
        test(policy, "suite")
        test_replay_channels()
    else:
        raise SystemExit("expected --console, --replay, --max8, --wasm or no arguments")
