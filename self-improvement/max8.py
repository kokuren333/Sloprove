"""Offline max8 strategies. One modeled unit per named event."""
from collections import Counter, deque
from dataclasses import dataclass

from max8_spec import oracle, validate

FIXED = ("scan", "deque")
THRESHOLDS = (1, 2, 4, 8, 16)
BEFORE = THRESHOLDS[0]
ALL_FIXED = (*FIXED, "cache")
CACHE_RULES = {f"cache-{k}": k for k in THRESHOLDS}


@dataclass(frozen=True)
class Run:
    outputs: tuple
    decisions: tuple
    events: Counter
    rolled_back: bool = False

    @property
    def cost(self):
        return sum(self.events.values())


def _scan(xs, start, events):
    events["read"] += 8
    events["compare"] += 7
    best = xs[start]
    for i in range(start + 1, start + 8):
        if xs[i] > best:
            best = xs[i]
    return best


def _maximum(q, xs, start, events):
    # Only an adjacent, already seeded window can reuse the queue.
    if q:
        events["expiration_test"] += 1
        if q[0][0] < start:
            q.popleft()
            events["pop"] += 1
        first = start + 7
    else:
        events["seed"] += 1
        first = start
    for i in range(first, start + 8):
        value = xs[i]
        events["read"] += 1
        while q:
            events["compare"] += 1
            if q[-1][1] > value:
                break
            q.pop()
            events["pop"] += 1
        q.append((i, value))
        events["push"] += 1
    events["lookup"] += 1
    return q[0][1]


def _cached(winner, xs, start, events):
    """One (absolute index, signed value) pair, private to an immutable row."""
    events["lookup"] += 1
    if winner is not None:
        events["expiration_test"] += 1
        if winner[0] >= start:
            incoming = xs[start + 7]
            events["read"] += 1
            events["compare"] += 1
            if incoming >= winner[1]:
                events["cache_write"] += 1
                return start + 7, incoming
            return winner
        events["expired"] += 1
        events["discard"] += 1

    events["seed"] += 1
    events["read"] += 8
    events["compare"] += 7
    index, best = start, xs[start]
    for i in range(start + 1, start + 8):
        value = xs[i]
        if value >= best:
            index, best = i, value
    events["cache_write"] += 1
    return index, best


def _attempt(xs, starts, policy, events):
    adaptive = policy not in ALL_FIXED
    reuse = "cache" if policy == "cache" or policy in CACHE_RULES else "deque"
    threshold = CACHE_RULES.get(policy, policy)
    previous, streak = None, 0
    active = policy if not adaptive else "scan"
    events["initialize"] += 1
    q = deque()
    winner = None
    decisions, outputs = [], []
    for start in starts:
        events["dispatch"] += 1
        if policy != "scan":
            adjacent = previous is not None and start == previous + 1
            previous = start
            events["detect"] += 1
            events["remember"] += 1
            if adaptive:
                streak = streak + 1 if adjacent else 0
                events["streak"] += 1
                events["threshold_test"] += 1
                requested = reuse if streak >= threshold else "scan"
                events["change_test"] += 1
                if requested != active:
                    active = requested
                    events["switch"] += 1
                    if active == "scan":
                        events["fallback"] += 1
            if not adjacent and (q or winner is not None):
                events["invalidate"] += 1
                events["discard"] += len(q) + int(winner is not None)
                q.clear()
                winner = None
        decisions.append(active)
        if active == "cache":
            winner = _cached(winner, xs, start, events)
            outputs.append(winner[1])
        elif active == "deque":
            outputs.append(_maximum(q, xs, start, events))
        else:
            outputs.append(_scan(xs, start, events))
    events["discard"] += len(q) + int(winner is not None)
    q.clear()
    events["cleanup"] += 1
    return tuple(outputs), tuple(decisions)


def _matches(outputs, expected):
    return (len(outputs) == len(expected)
            and all(type(x) is int and x == y for x, y in zip(outputs, expected)))


def checked(xs, starts, policy):
    """Stage a complete row. A rejected proposal can only retry as fixed scan."""
    if not ((type(policy) is str and (policy in ALL_FIXED or policy in CACHE_RULES))
            or (type(policy) is int and policy in THRESHOLDS)):
        raise ValueError("unknown max8 policy")
    validate(xs, starts)
    events = Counter(validation=len(xs) + len(starts) + 2)
    outputs, decisions = _attempt(xs, starts, policy, events)
    expected = oracle(xs, starts)
    events["oracle_validation"] += len(xs) + len(starts) + 2
    events["oracle_scan"] += 15 * len(starts)
    events["check"] += 1 + len(starts)
    rejected = not _matches(outputs, expected)
    if rejected:
        if policy in ALL_FIXED:
            raise RuntimeError("fixed max8 mismatch")
        events.update(("rollback", "switch", "fallback"))
        outputs, decisions = _attempt(xs, starts, "scan", events)
        events["check"] += 1 + len(starts)
        if not _matches(outputs, expected):
            raise RuntimeError("max8 rollback mismatch")
    events["publish"] += len(starts)
    return Run(outputs, decisions, events, rejected)
