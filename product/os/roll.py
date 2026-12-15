"""Offline eight-sample alert windows over checked Lean RV64 traces."""

import re
from dataclasses import dataclass
from typing import Tuple

from lifecycle import TRANSITIONS, parse_controls
from schedule import FailedRetry

WIDTH = 8
MAX_STRIDE = 2
STRIDES = {"direct": 0, "rolling": 1, "stride2": MAX_STRIDE, "adaptive": MAX_STRIDE}


@dataclass(frozen=True)
class Intent:
    generation: str
    threshold: int
    samples: Tuple[int, ...]
    starts: Tuple[int, ...]
    controls: Tuple[Tuple[int, str], ...]
    width: int = WIDTH


@dataclass(frozen=True)
class PredicateIntent(Intent):
    """The caller selects this lifecycle. Only the predicate comes from p1."""


@dataclass(frozen=True)
class Extension:
    threshold: int
    width: int


def requirement(generation, cut, samples, work, controls=None):
    if cut != 7:
        raise ValueError("unsupported_threshold")
    starts = parse_starts(samples, work)
    if controls is None:
        actions = ((0, "add"), (0, "enable"), (len(starts), "revert"))
        return PredicateIntent(generation, cut, samples, starts, actions)
    return Intent(generation, cut, samples, starts, parse_controls(controls, len(starts)))


def parse_starts(samples, work):
    if len(samples) < WIDTH:
        raise ValueError("invalid_stream")
    count = len(samples) - WIDTH + 1
    if work == "all":
        starts = tuple(range(count))
    else:
        if len(work) > 160 or work.count(",") >= count:
            raise ValueError("invalid_starts")
        indices = []
        for token in work.split(","):
            if not re.fullmatch(r"0|[1-9][0-9]?", token):
                raise ValueError("invalid_starts")
            index = int(token)
            if index >= count or (indices and index <= indices[-1]):
                raise ValueError("invalid_starts")
            indices.append(index)
        starts = tuple(indices)
    return starts


def window_mode(starts, index, cache, policy, costs):
    limit = STRIDES[policy]
    if not limit:
        return "direct"
    start = starts[index]
    costs["probes"] += 1
    if cache is not None and 1 <= start - cache[0] <= limit:
        return "update"
    if policy != "adaptive":
        return "seed"
    # Look only at the next request in this job, independent of vetoes.
    costs["decisions"] += 1
    if index + 1 < len(starts) and 1 <= starts[index + 1] - start <= limit:
        return "seed"
    return "direct"


def evaluate(blocks, start, cache, mode, name, costs, *, inject_into=None):
    bits = blocks["compact_bits" if name == "compact" else "pair_bits"]
    if mode == "update":
        previous, value = cache
        for i in range(previous, start):
            value -= bits[i]
        for i in range(previous + WIDTH, start + WIDTH):
            value += bits[i]
        calls = 2 * (start - previous)
    else:
        value = sum(bits[start:start + WIDTH])
        calls = WIDTH
    # Charge a direct original-pair oracle on every try, even a veto.
    costs["loads"] += calls + WIDTH
    costs["arithmetic"] += calls + WIDTH
    costs["block_steps"] += calls * blocks[name]["fuel"] + WIDTH * blocks["original"]["fuel"]
    costs["checks"] += 1
    # The caller fixture changes only the private result. A broken underlying
    # trace must still fail, even if a flip would make it agree.
    observed = value if inject_into is None else value ^ 1
    reference = blocks["counts"][start]
    if observed != reference:
        if inject_into is None or value != reference:
            raise ValueError("inconsistent_replay")
        inject_into.append(dict(start=start, block=name, before=value, after=observed))
        return None, calls
    if inject_into is not None:
        raise ValueError("inconsistent_replay")
    return value, calls


def replay(pin, blocks, veto, policy, block="compact", offered=False):
    fail_retry = isinstance(veto, FailedRetry)
    if fail_retry:
        veto = veto.index
        if not isinstance(pin, PredicateIntent) or not 0 <= veto < len(pin.starts):
            raise ValueError("invalid_veto")
    costs = dict(admission=1 + int(offered), lifecycle=0, dispatch=0, lookup=0,
                 decisions=0, probes=0, stores=0, loads=0, block_steps=0,
                 arithmetic=0, checks=0, recovery=0, commits=0, yields=0)
    events, trace, counts, mismatches = [], [], [], []
    state = "empty"
    action_index = 0
    cache = retry = None

    def boundary(tick):
        nonlocal state, cache, action_index
        while policy == "adaptive" and retry is None and action_index < len(pin.controls):
            at, action = pin.controls[action_index]
            if at != tick:
                break
            state = TRANSITIONS[state][action]
            # Even disable and enable at the same tick break continuity.
            cache = None
            events.append([action, at])
            costs["lifecycle"] += 1
            action_index += 1

    for tick, start in enumerate(pin.starts):
        boundary(tick)
        costs["dispatch"] += 1
        enabled = retry is None and (policy != "adaptive" or state == "active")
        mode = window_mode(pin.starts, tick, cache, policy if enabled else "direct", costs)
        name = block if retry is None else "original"
        costs["lookup"] += 1
        value, calls = evaluate(blocks, start, cache, mode, name, costs,
                                inject_into=mismatches if tick == veto else None)
        trace.append(dict(start=start, state=state, mode=mode, calls=calls, block=name,
                          veto=value is None))
        if value is None:
            events.append(["rollback", tick])
            costs["recovery"] += 1
            if state != "empty":
                state = "empty"
                events.append(["revert", tick])
                costs["lifecycle"] += 1
            cache = None
            retry = dict(tick=len(counts), start=start, block="original")
            costs["lookup"] += 1
            value, _ = evaluate(blocks, start, cache, "direct", "original", costs,
                                inject_into=mismatches if fail_retry else None)
            if value is None:
                events.append(["refuse", tick])
                costs["recovery"] += 1
                break
        # Only the surviving attempt can publish or replace the saved count.
        if mode != "direct" and retry is None:
            cache = (start, value)
            costs["stores"] += 1
        else:
            cache = None
        counts.append(value)
        costs["commits"] += 1
        costs["yields"] += 1

    boundary(len(counts))
    end = veto if fail_retry else len(pin.starts)
    failures = int(veto is not None) + int(fail_retry)
    expected = [blocks["counts"][start] for start in pin.starts[:end]]
    if (state != "empty" or costs["recovery"] != failures or len(mismatches) != failures
            or costs["checks"] != end + failures or counts != expected
            or [row["start"] for row in trace] != list(pin.starts[:end + int(fail_retry)])
            or (retry is not None and cache is not None)):
        raise ValueError("inconsistent_replay")
    result = dict(policy=policy, block=block, counts=counts, events=events, trace=trace,
                  activations=sum(action == "enable" for action, _ in events),
                  active=state == "active", occupied=state != "empty", retry=retry,
                  attempts=costs["checks"], costs=costs, units=sum(costs.values()))
    if isinstance(pin, PredicateIntent):
        result["mismatches"] = mismatches
    return result


def compare(pin, blocks, extension, veto, offered):
    if extension is not None and extension != Extension(pin.threshold, WIDTH):
        raise ValueError("ineligible_extension")
    selected = replay(pin, blocks, veto, "adaptive" if extension else "direct", offered=offered)
    fixed = [replay(pin, blocks, veto, policy, block)
             for block in ("compact", "original") for policy in ("direct", "rolling")]
    # Preserve the original row order and tie breaking.
    fixed.extend(replay(pin, blocks, veto, "stride2", block) for block in ("compact", "original"))
    best = min(fixed, key=lambda row: row["units"])
    return dict(selected=selected, fixed=fixed, best_fixed=best,
                delta_units=selected["units"] - best["units"])
