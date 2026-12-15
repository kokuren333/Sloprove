"""Offline cooperative replay over the two Lean execution traces."""

from dataclasses import dataclass
from typing import Optional, Tuple


@dataclass(frozen=True)
class Intent:
    generation: str
    threshold: int
    samples: Tuple[int, ...]
    max_batch: int
    delay: int
    ready: str

    @property
    def default(self):
        # Largest fixed quantum safe even if a peer arrives on the first call.
        return min(self.max_batch, self.delay)


@dataclass(frozen=True)
class Extension:
    threshold: int
    batch: int


@dataclass(frozen=True)
class FailedRetry:
    """Caller fixture for two private mismatches at one p1 sample or window."""
    index: int


def fixed_allowed(intent, batch):
    """Hindsight baseline. A veto only shortens a batch before safe fallback."""
    if not 1 <= batch <= intent.max_batch:
        return False
    return all(min(batch - i % batch, len(intent.samples) - i) <= intent.delay
               for i, request in enumerate(intent.ready) if request == "1")


def replay(intent, blocks, batch, veto, *, original=False,
           extension: Optional[Extension] = None, refused=False):
    """Run one stream. A peer request arrives once, before its sample's first try."""
    fail_retry = isinstance(veto, FailedRetry)
    if fail_retry:
        veto = veto.index
        if not 0 <= veto < len(intent.samples) or intent.max_batch != 1 or "1" in intent.ready:
            raise ValueError("invalid_veto")
    costs = dict(admission=1 + int(refused or extension is not None),
                 lifecycle=0, dispatch=0, lookup=0, polls=0,
                 block_steps=0, checks=0, commits=0, yields=0, service=0, recovery=0)
    trace, events, published, mismatches = [], [], [], []
    slot = None
    enabled = False
    if extension is not None:
        if (extension.threshold != intent.threshold or
                not 1 <= extension.batch <= intent.max_batch):
            raise ValueError("ineligible_extension")
        slot = extension
        events.append(["add", 0])
        enabled = True
        events.append(["enable", 0])
    elif not fixed_allowed(intent, batch):
        raise ValueError("ineligible_batch")

    cursor = attempts = max_wait = hits = 0
    recovered = False
    while cursor < len(intent.samples):
        start = cursor
        compact = not (original or recovered)
        if enabled:
            quantum = slot.batch
        else:
            quantum = intent.default if recovered else batch
        costs["dispatch"] += 1
        costs["lookup"] += 1
        if compact and start:
            hits += 1
        pending = []
        failed = False
        bits = []
        for _ in range(quantum):
            if cursor == len(intent.samples):
                break
            # A retry has already released and serviced its peer.
            if intent.ready[cursor] == "1" and not (recovered and cursor == veto):
                pending.append(attempts)
            attempts += 1
            block = "compact" if compact else "original"
            bit = blocks["compact_bits" if compact else "pair_bits"][cursor]
            costs["block_steps"] += blocks[block]["fuel"]
            costs["checks"] += 1
            # Faults affect only the private result, never the checked Lean traces.
            inject = cursor == veto and (not recovered or fail_retry)
            observed = bit ^ int(inject)
            if observed != int(intent.samples[cursor] < intent.threshold):
                if not inject:
                    raise ValueError("inconsistent_replay")
                mismatches.append(dict(index=cursor, block=block, before=bit, after=observed))
                failed = True
                break
            published.append((cursor, observed))
            bits.append(str(observed))
            cursor += 1
            costs["commits"] += 1
            if enabled:
                costs["polls"] += 1
                if pending and attempts - pending[0] >= intent.delay:
                    break

        waits = [attempts - release for release in pending]
        if waits:
            max_wait = max(max_wait, waits[0])
        if max_wait > intent.delay:
            raise ValueError("service_overrun")
        costs["yields"] += 1
        costs["service"] += len(waits)
        trace.append(dict(first=start, block=block, bits="".join(bits),
                          waits=waits, veto=failed))
        if failed:
            costs["recovery"] += 1
            if recovered:
                # The slot was cleared before this sole retry. Stop before publication.
                events.append(["refuse", cursor])
                break
            # Discard the tentative bit. Retry the same cursor on the original pair.
            recovered = True
            events.append(["rollback", cursor])
        if enabled and (failed or cursor == len(intent.samples)):
            enabled = False
            events.append(["disable", cursor])
            slot = None
            events.append(["revert", cursor])

    end = veto if fail_retry else len(intent.samples)
    expected = [(i, int(x < intent.threshold)) for i, x in enumerate(intent.samples[:end])]
    failures = int(veto is not None) + int(fail_retry)
    if (published != expected or cursor != end or costs["service"] != intent.ready.count("1")
            or attempts != end + failures or len(mismatches) != failures
            or recovered != (veto is not None) or enabled or slot is not None):
        raise ValueError("inconsistent_replay")
    costs["lifecycle"] = len(events) - costs["recovery"]
    result = dict(alerts=sum(bit for _, bit in published), attempts=attempts,
                  max_wait=max_wait, costs=costs, units=sum(costs.values()),
                  compact_reuses=hits, events=events, trace=trace,
                  activations=int(extension is not None), active=enabled,
                  occupied=slot is not None, final_batch=intent.default)
    if fail_retry:
        result["mismatches"] = mismatches
    return result


def compare(intent, blocks, extension, veto, offered):
    selected = replay(intent, blocks, intent.default, veto, extension=extension,
                      refused=offered and extension is None)
    fixed = []
    for original in (False, True):
        for batch in range(1, intent.max_batch + 1):
            if not fixed_allowed(intent, batch):
                continue
            row = replay(intent, blocks, batch, veto, original=original)
            fixed.append(dict(batch=batch, block="original" if original else "compact",
                              costs=row["costs"], units=row["units"], alerts=row["alerts"],
                              max_wait=row["max_wait"], compact_reuses=row["compact_reuses"]))
    best = min(fixed, key=lambda row: row["units"])
    return dict(selected=selected, fixed=fixed, best_fixed=best,
                delta_units=selected["units"] - best["units"])
