"""Two independently pinned ROLL 8 queues on the FAIR 2 publication clock."""

from collections import Counter
from dataclasses import dataclass, replace
from itertools import product
from typing import Dict, Tuple

import fair
import roll
from lifecycle import parse_controls

FIXED = ("direct", "rolling", "stride2")
CHOICES = tuple(product(("compact", "original"), range(1, 5), FIXED, FIXED))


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


@dataclass(frozen=True)
class Session(Intent):
    phase_length: int = 1


def session(pin, length):
    # Swap just the two start lists. Keep releases and active service identical.
    n = len(pin.starts["A"])
    if (length not in ("1", "2", "3", "4") or len(pin.starts["B"]) != n
            or pin.controls != ((0, "add"), (0, "enable"), (2 * n, "revert"))):
        raise ValueError("invalid_session")
    return Session(**vars(pin), phase_length=int(length))


def check_artifacts(pin, blocks):
    if (pin.threshold != 7 or pin.width != 8 or pin.wait != 2
            or blocks["compact"] != dict(hex="13257500", fuel=1)
            or blocks["original"] != dict(hex="930570003325b500", fuel=2)):
        raise ValueError("inconsistent_reference")


def review(pin, candidate, blocks):
    check_artifacts(pin, blocks)

    def expression(spec):
        return dict(mask=f"if x < {spec.threshold} then 1 else 0", sum_width=spec.width)

    return dict(version="os1", generation=pin.generation, input="x : Int (signed i32)",
                output="Int", intent=expression(pin), decoded=expression(candidate) if candidate else None,
                allowed_effects=[], eligible=candidate is not None and blocks["matched"],
                compact=dict(blocks["compact"]), original=dict(blocks["original"]))


def requirement(generation, cut, samples, work_a, work_b, arrivals, controls):
    if cut != 7:
        raise ValueError("unsupported_threshold")
    starts = dict(A=roll.parse_starts(samples, work_a), B=roll.parse_starts(samples, work_b))
    lengths = {job: len(seq) for job, seq in starts.items()}
    return Intent(generation, cut, samples, starts, fair.parse_arrivals(arrivals, lengths),
                  parse_controls(controls, sum(lengths.values())))


def replay(pin, blocks, veto, policies, *, batch=fair.WAIT, block="compact", offered=False,
           learn=False):
    admitted = learn or policies == dict(A="adaptive", B="adaptive")
    costs = fair.service_costs(offered)
    costs.update(probes=0, stores=0, clears=0, loads=0, arithmetic=0)
    if isinstance(pin, Session):
        costs["reset"] = 1
    if learn:
        costs.update(preference_reads=2, observation_resets=2, observations=0,
                     scores=0, preference_writes=0)
        last, adjacent, two = {}, dict(A=0, B=0), dict(A=0, B=0)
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
        # Observe even direct recounts, independently of the rolling caches.
        if learn and not costs["recovery"]:
            costs["observations"] += 1
            if job in last:
                gap = item["start"] - last[job]
                adjacent[job] += int(gap == 1)
                two[job] += int(gap == 2)
            last[job] = item["start"]
        if item["mode"] != "direct":
            cache[job] = (item["start"], item["value"])
            costs["stores"] += 1
        elif job in cache:
            del cache[job]
            costs["clears"] += 1

    row = fair.dispatch(pin, expected, veto, costs, attempt, admitted=admitted,
                        batch=batch, original=block == "original", reset=reset, commit=commit)
    row.update(counts=row.pop("published"), policies=policies, block=block, batch=batch)
    if learn:
        # Only a successful whole invocation can replace the two preferences.
        if row["retry"] is None:
            policies = {j: preference(len(row["counts"][j]), adjacent[j], two[j]) for j in "AB"}
            costs.update(scores=4, preference_writes=2)
        row.update(retained=policies, units=sum(costs.values()))
    return row


def compare(pin, blocks, extension, veto, offered):
    if extension is not None and extension != roll.Extension(pin.threshold, pin.width):
        raise ValueError("ineligible_extension")
    if isinstance(pin, Session):
        return compare_session(pin, blocks, extension, veto, offered)
    policy = "adaptive" if extension else "direct"
    selected = replay(pin, blocks, veto, dict(A=policy, B=policy), offered=offered)
    fixed = []
    best = None
    for block, batch, a, b in CHOICES:
        row = replay(pin, blocks, veto, dict(A=a, B=b), block=block, batch=batch)
        if best is None or row["units"] < best["units"]:
            best = row
        # Keep only the winning fixed trace. All trials still check every attempt.
        fixed.append({key: value for key, value in row.items() if key != "trace"})
    return dict(selected=selected, fixed=fixed, best_fixed=best,
                delta_units=selected["units"] - best["units"])


def preference(n, adjacent, two):
    # Each avoided compact call saves a load, one instruction and an addition.
    # Both reuse options pay one probe and store per window and a final clear.
    overhead = 2 * n + 1
    one = adjacent * (roll.WIDTH - 2) * 3 - overhead
    both = one + two * (roll.WIDTH - 4) * 3
    return max(FIXED, key=dict(direct=0, rolling=one, stride2=both).get)


def compare_session(pin, blocks, extension, veto, offered):
    learn = extension is not None
    policies = dict.fromkeys("AB", "stride2" if learn else "direct")
    runs = 2 * pin.phase_length
    selected = dict(costs=Counter(), prefix_units=[], invocations=[])
    fixed = [dict(block=b, batch=q, policies=dict(A=a, B=p), costs=Counter(), prefix_units=[])
             for b, q, a, p in CHOICES]
    winners, deltas = [], []

    def accumulate(total, row):
        total["costs"].update(row["costs"])
        total["units"] = sum(total["costs"].values())
        total["prefix_units"].append(total["units"])

    for i in range(runs):
        if i == pin.phase_length:
            pin = replace(pin, starts=dict(A=pin.starts["B"], B=pin.starts["A"]))
        check_artifacts(pin, blocks)
        fault = veto if i == runs - 1 else None
        row = replay(pin, blocks, fault, policies, offered=offered, learn=learn)
        if learn:
            policies = row["retained"]
        accumulate(selected, row)
        selected["invocations"].append(row)
        # No fixed result or later workload participates in the decision.
        for total in fixed:
            trial = replay(pin, blocks, fault, total["policies"],
                           block=total["block"], batch=total["batch"])
            accumulate(total, trial)
        winner = min(range(len(fixed)), key=lambda k: fixed[k]["units"])
        winners.append(winner)
        deltas.append(selected["units"] - fixed[winner]["units"])
    selected.update(attempts=selected["costs"]["checks"], publications=selected["costs"]["commits"])
    return dict(selected=selected, fixed=fixed, best_fixed=fixed[winners[-1]],
                prefix_best_indices=winners, prefix_delta_units=deltas, delta_units=deltas[-1])
