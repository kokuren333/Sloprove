"""Two independently pinned ROLL 8 queues on the FAIR 2 publication clock."""

from dataclasses import dataclass
from itertools import product
from typing import Dict, Tuple

import fair
import roll
from lifecycle import parse_controls

FIXED = ("direct", "rolling", "stride2")


@dataclass(frozen=True)
class Intent:
    generation: str
    threshold: int
    samples: Tuple[int, ...]
    starts: Dict[str, Tuple[int, ...]]
    arrivals: Tuple[Tuple[int, str, int], ...]
    controls: Tuple[Tuple[int, str], ...]
    width: int = roll.WIDTH
    wait: int = fair.WAIT


def requirement(generation, cut, samples, work_a, work_b, arrivals, controls):
    if cut != 7:
        raise ValueError("unsupported_threshold")
    starts = dict(A=roll.parse_starts(samples, work_a), B=roll.parse_starts(samples, work_b))
    lengths = {job: len(seq) for job, seq in starts.items()}
    return Intent(generation, cut, samples, starts, fair.parse_arrivals(arrivals, lengths),
                  parse_controls(controls, sum(lengths.values())))


def replay(pin, blocks, veto, policies, *, batch=fair.WAIT, block="compact", offered=False):
    admitted = policies == dict(A="adaptive", B="adaptive")
    costs = fair.service_costs(offered)
    costs.update(probes=0, stores=0, clears=0, loads=0, arithmetic=0)
    cache = {}
    expected = {j: [blocks["counts"][i] for i in seq] for j, seq in pin.starts.items()}

    def reset():
        costs["clears"] += len(cache)
        cache.clear()

    def attempt(job, index, name, active, recovered):
        starts = pin.starts[job]
        start = starts[index]
        saved = cache.get(job)
        policy = "direct" if recovered or (admitted and not active) else policies[job]
        mode = roll.window_mode(starts, index, saved, policy, costs)
        value, calls = roll.evaluate(blocks, start, saved, mode, name, costs)
        return dict(start=start, previous=saved[0] if saved else None,
                    mode=mode, calls=calls, value=value)

    def commit(job, item):
        if item["mode"] != "direct":
            cache[job] = (item["start"], item["value"])
            costs["stores"] += 1
        elif job in cache:
            del cache[job]
            costs["clears"] += 1

    row = fair.dispatch(pin, expected, veto, costs, attempt, admitted=admitted,
                        batch=batch, original=block == "original", reset=reset, commit=commit)
    row.update(counts=row.pop("published"), policies=policies, block=block, batch=batch)
    return row


def compare(pin, blocks, extension, veto, offered):
    if extension is not None and extension != roll.Extension(pin.threshold, pin.width):
        raise ValueError("ineligible_extension")
    policy = "adaptive" if extension else "direct"
    selected = replay(pin, blocks, veto, dict(A=policy, B=policy), offered=offered)
    fixed = []
    best = None
    for block, batch, a, b in product(("compact", "original"), range(1, 5), FIXED, FIXED):
        row = replay(pin, blocks, veto, dict(A=a, B=b), block=block, batch=batch)
        if best is None or row["units"] < best["units"]:
            best = row
        # Keep only the winning fixed trace. All trials still check every attempt.
        fixed.append({key: value for key, value in row.items() if key != "trace"})
    return dict(selected=selected, fixed=fixed, best_fixed=best,
                delta_units=selected["units"] - best["units"])
