"""Offline max8 strategies. One modeled unit per named event."""
from collections import Counter, deque
from dataclasses import dataclass

from max8_spec import oracle, validate

FIXED = ("scan", "deque")
THRESHOLDS = (1, 2, 4, 8, 16)
BEFORE = THRESHOLDS[0]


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


def _attempt(xs, starts, policy, events):
    adaptive = policy not in FIXED
    previous, streak = None, 0
    use_queue = policy == "deque"
    events["initialize"] += 1
    q = deque()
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
                requested = streak >= policy
                events["change_test"] += 1
                if requested != use_queue:
                    use_queue = requested
                    events["switch"] += 1
                    if not use_queue:
                        events["fallback"] += 1
            if q and not adjacent:
                events["invalidate"] += 1
                events["discard"] += len(q)
                q.clear()
        decisions.append("deque" if use_queue else "scan")
        outputs.append(_maximum(q, xs, start, events) if use_queue
                       else _scan(xs, start, events))
    events["discard"] += len(q)
    q.clear()
    events["cleanup"] += 1
    return tuple(outputs), tuple(decisions)


def _matches(outputs, expected):
    return (len(outputs) == len(expected)
            and all(type(x) is int and x == y for x, y in zip(outputs, expected)))


def checked(xs, starts, policy):
    """Stage a complete row. A rejected proposal can only retry as fixed scan."""
    if not ((type(policy) is str and policy in FIXED)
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
        if policy in FIXED:
            raise RuntimeError("fixed max8 mismatch")
        events.update(("rollback", "switch", "fallback"))
        outputs, decisions = _attempt(xs, starts, "scan", events)
        events["check"] += 1 + len(starts)
        if not _matches(outputs, expected):
            raise RuntimeError("max8 rollback mismatch")
    events["publish"] += len(starts)
    return Run(outputs, decisions, events, rejected)
