"""Two FIFO queues sharing one independently checked COUNT_LT stream."""

import re
from dataclasses import dataclass
from typing import Tuple

WAIT = 2
GRANTS = (4, 1, 2)  # Peer queue has zero, one or at least two ready samples.
TRANSITIONS = {
    "empty": {"add": "staged"},
    "staged": {"enable": "active", "revert": "empty"},
    "active": {"disable": "staged", "revert": "empty"},
}


@dataclass(frozen=True)
class Intent:
    generation: str
    threshold: int
    samples: Tuple[int, ...]
    arrivals: Tuple[Tuple[int, str, int], ...]
    controls: Tuple[Tuple[int, str], ...]
    default: int = WAIT


@dataclass(frozen=True)
class Extension:
    threshold: int
    wait: int


def requirement(generation, cut, samples, arrivals, controls):
    """Both clocks count global publications. No arrival depends on a grant."""
    if cut != 7:
        raise ValueError("unsupported_threshold")
    if len(arrivals) > 111 or arrivals.count(",") >= 16:
        raise ValueError("invalid_arrivals")
    releases = []
    totals = dict(A=0, B=0)
    for token in arrivals.split(","):
        m = re.fullmatch(r"(0|[1-9][0-9]{0,2})([AB])([1-9][0-9]?)", token)
        if not m:
            raise ValueError("invalid_arrivals")
        at, job, count = int(m[1]), m[2], int(m[3])
        # A release beyond the total already available would stall the clock.
        if (releases and at < releases[-1][0]) or at > sum(totals.values()):
            raise ValueError("invalid_arrivals")
        totals[job] += count
        releases.append((at, job, count))
    if totals != dict(A=len(samples), B=len(samples)):
        raise ValueError("invalid_arrivals")

    if len(controls) > 79 or controls.count(",") >= 8:
        raise ValueError("invalid_controls")
    actions = []
    state = "empty"
    for token in ([] if controls == "-" else controls.split(",")):
        m = re.fullmatch(r"(0|[1-9][0-9]{0,2})(add|enable|disable|revert)", token)
        if not m:
            raise ValueError("invalid_controls")
        at, action = int(m[1]), m[2]
        if (at > 2 * len(samples) or (actions and at < actions[-1][0])
                or action not in TRANSITIONS[state]):
            raise ValueError("invalid_controls")
        state = TRANSITIONS[state][action]
        actions.append((at, action))
    if state != "empty":
        raise ValueError("invalid_controls")
    return Intent(generation, cut, samples, tuple(releases), tuple(actions))


def replay(pin, blocks, veto, *, admitted=False, offered=False, batch=WAIT, original=False):
    costs = dict(admission=1 + int(offered), lifecycle=0, arrivals=0, dispatch=0,
                 lookup=0, decisions=0, polls=0, block_steps=0, checks=0,
                 commits=0, yields=0, recovery=0)
    ready = dict(A=0, B=0)
    published = dict(A=[], B=[])
    waits = dict(A=0, B=0)
    state = "empty"
    turn = "A"
    released = actions = activations = peak = stops = 0
    recovered = False
    trace, events = [], []
    retry = None
    total = 2 * len(pin.samples)

    def boundary():
        nonlocal released, actions, activations, state
        tick = costs["commits"]
        while released < len(pin.arrivals) and pin.arrivals[released][0] == tick:
            _, job, count = pin.arrivals[released]
            ready[job] += count
            released += 1
            costs["arrivals"] += 1
        while admitted and not recovered and actions < len(pin.controls):
            at, action = pin.controls[actions]
            if at != tick:
                break
            state = TRANSITIONS[state][action]
            activations += int(action == "enable")
            events.append([action, tick])
            actions += 1
            costs["lifecycle"] += 1

    def attempt(index, pair):
        costs["block_steps"] += blocks["original" if pair else "compact"]["fuel"]
        costs["checks"] += 1
        return blocks["pair_bits" if pair else "compact_bits"][index]

    boundary()
    while costs["commits"] < total:
        other = "B" if turn == "A" else "A"
        job, peer = (turn, other) if ready[turn] else (other, turn)
        if not ready[job]:
            raise ValueError("stalled_queue")
        turn = peer
        grant = WAIT if recovered else batch
        if state == "active":
            grant = GRANTS[min(ready[peer], 2)]
            costs["decisions"] += 1
        costs["dispatch"] += 1
        costs["lookup"] += 1
        pair = original or recovered
        row = dict(job=job, first=len(published[job]), peer=ready[peer], grant=grant,
                   state=state, block="original" if pair else "compact", bits="", veto=None)
        for _ in range(grant):
            index = len(published[job])
            bit = attempt(index, pair)
            if (job, index) == veto:
                # Retry privately before any tick, queue update or publication.
                row["veto"] = index
                events.append(["rollback", costs["commits"]])
                recovered = True
                costs["recovery"] += 1
                if state != "empty":
                    state = "empty"
                    events.append(["revert", costs["commits"]])
                    costs["lifecycle"] += 1
                costs["lookup"] += 1
                retry = dict(job=job, index=len(published[job]), tick=costs["commits"],
                             block="original")
                bit = attempt(index, True)
            published[job].append((index, bit))
            row["bits"] += str(bit)
            ready[job] -= 1
            waits[job] = 0
            if ready[peer]:
                waits[peer] += 1
                peak = max(peak, waits[peer])
            costs["commits"] += 1
            costs["polls"] += 1
            before = actions
            boundary()
            if (row["veto"] is not None or actions != before or not ready[job]
                    or len(row["bits"]) == grant):
                break
            if waits[peer] >= WAIT:
                stops += 1
                break
        costs["yields"] += 1
        trace.append(row)

    expected = [(i, int(x < pin.threshold)) for i, x in enumerate(pin.samples)]
    if (any(items != expected for items in published.values()) or any(ready.values())
            or released != len(pin.arrivals) or peak > WAIT or state != "empty"
            or costs["recovery"] != int(veto is not None)):
        raise ValueError("inconsistent_replay")
    return dict(alerts={j: sum(bit for _, bit in items) for j, items in published.items()},
                attempts=costs["checks"], max_wait=peak, guard_stops=stops, events=events,
                activations=activations, active=state == "active", occupied=state != "empty",
                compact_reuses=max(0, sum(r["block"] == "compact" for r in trace) - 1),
                retry=retry, trace=trace, costs=costs, units=sum(costs.values()))


def compare(pin, blocks, extension, veto, offered):
    if extension is not None and extension != Extension(pin.threshold, WAIT):
        raise ValueError("ineligible_extension")
    selected = replay(pin, blocks, veto, admitted=extension is not None, offered=offered)
    fixed = []
    for original in (False, True):
        for batch in range(1, 5):
            row = replay(pin, blocks, veto, batch=batch, original=original)
            fixed.append(dict(batch=batch, block="original" if original else "compact", **row))
    best = min(fixed, key=lambda row: row["units"])
    return dict(selected=selected, fixed=fixed, best_fixed=best,
                delta_units=selected["units"] - best["units"])
