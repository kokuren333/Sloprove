"""Offline eight-sample alert windows over checked Lean RV64 traces."""

import re
from dataclasses import dataclass
from typing import Tuple

from lifecycle import TRANSITIONS, parse_controls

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
class Extension:
    threshold: int
    width: int


def requirement(generation, cut, samples, work, controls):
    if cut != 7:
        raise ValueError("unsupported_threshold")
    starts = parse_starts(samples, work)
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


def evaluate(blocks, start, cache, mode, name, costs):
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
    if value != blocks["counts"][start]:
        raise ValueError("inconsistent_replay")
    return value, calls


def replay(pin, blocks, veto, policy, block="compact", offered=False):
    costs = dict(admission=1 + int(offered), lifecycle=0, dispatch=0, lookup=0,
                 decisions=0, probes=0, stores=0, loads=0, block_steps=0,
                 arithmetic=0, checks=0, recovery=0, commits=0, yields=0)
    events, trace, counts = [], [], []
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
        value, calls = evaluate(blocks, start, cache, mode, name, costs)
        row = dict(start=start, state=state, mode=mode, calls=calls, block=name, veto=tick == veto)
        if tick == veto:
            events.append(["rollback", tick])
            costs["recovery"] += 1
            if state != "empty":
                state = "empty"
                events.append(["revert", tick])
                costs["lifecycle"] += 1
            cache = None
            retry = dict(tick=len(counts), start=start, block="original")
            costs["lookup"] += 1
            value, _ = evaluate(blocks, start, cache, "direct", "original", costs)
        # Only the surviving attempt can publish or replace the saved count.
        if mode != "direct" and retry is None:
            cache = (start, value)
            costs["stores"] += 1
        else:
            cache = None
        counts.append(value)
        trace.append(row)
        costs["commits"] += 1
        costs["yields"] += 1

    boundary(len(counts))
    if state != "empty" or costs["recovery"] != int(veto is not None):
        raise ValueError("inconsistent_replay")
    return dict(policy=policy, block=block, counts=counts, events=events, trace=trace,
                activations=sum(action == "enable" for action, _ in events),
                active=state == "active", occupied=state != "empty", retry=retry,
                attempts=costs["checks"], costs=costs, units=sum(costs.values()))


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
