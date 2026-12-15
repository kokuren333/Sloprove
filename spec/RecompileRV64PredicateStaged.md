# Staged RV64 COUNT_LT 7 replay

2026-12-16 · Can the [two-queue executor](RecompileRV64PredicateInterleave.md)
advance staged releases exactly once per publication even if the first
window after release fails twice? Predict a handoff after seven A windows,
a different failed job after the publication-12 yield, unchanged slots
and scores on refusal, and a loss to fixed rolling on changing work.

## Primary evidence checked 2026-12-16

- [Linux 6.17 NAPI datapath](https://docs.kernel.org/6.17/networking/napi.html#datapath-api)
  limits receive work per poll. Finishing exactly at the limit needs
  special handling because returning the full budget invites another
  poll. Separate attempted tickets, installations and completion. Force a
  failed retry on ticket 32 to distinguish exhaustion from success.
- [DPDK 24.11 rte_eth_rx_burst](https://doc.dpdk.org/api-24.11/rte__ethdev_8h.html)
  returns actual work up to the request. A full burst can leave work
  queued. Repeating until a short burst suits draining but could delay
  a newly ready peer here. Recheck peer readiness each window, even
  inside a four-window grant. Neither API guarantees a wait bound,
  signed equivalence or rollback.

## Contract

Use `Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged.replayStaged`
with caller-owned policy, initially cold scores and the prior
[score contract](RecompileRV64PredicateScores.md). Only the nine bytes
`1:i32:x<7` are proposed. Require two complete 16-window preflights
before issuing any ticket. Each window uses eight signed i32 samples,
fresh dead-a1 entries, exact little-endian pair at fuel two and single
at one. Reserve 512 body instructions per FIFO including retries.
A denial returns the old scores and no receipt.

Inspecting runtime `c4dd0259` in `runtime/queues.h` and `runtime/kernel.c`
showed that rolling profiles pass fixed four. Dynamic grants with rolling
and learning with a lifecycle yield are Lean controls. The guest declines
learning on the lifecycle profile. Model only its scheduling yield here.

- Start with cumulative releases (8,0). At 5, 12 and 28 successful
  publications expose (8,4), (16,12) and (16,16). Use [FAIR](RecompileRV64Fair.md)
  pick and plan. Dynamic grants request 4, 1 or 2 for peer depth 0, 1
  or greater. Zero tags continue a grant. Discard unused credit on
  yield. A retry stays private and an uninstalled result ends service.
- `schedule` checks the four complete routes by kernel reduction. Its
  independent audit tracks FIFO ordinals, releases and both global
  waits without resets at dispatch. `binding` and `simulation` connect
  online attempts to the exact preflight queues and signed oracle.
  `guarded` transfers the two-peer-publication limit to committed
  prefixes. This bounds a ready head until service or global refusal.
- `job_prefix` uses the existing recovery and RV64 recompilation proofs
  for typed signed prefixes, safe slots, full completion and budgets.
  Across both jobs allow 32 tickets, 512 calls, 1,024 body instructions
  and 32 selector checks. `terminal` retains both slots and scores,
  adds one private failed row and skips the suffix. `last_completed`
  permits changing policies between requests. Only eight logical score
  bits cross requests. Allow two 263-bit slots and 12 bytes of blocks
  plus input, counters, drafts, reports and caller space.

## Experiment and results

Use both 38-sample runtime streams. Train on profile m (starts i and
2i), retaining (0,15). Profile p switches from strides (1,2) to (2,1)
after eight advances. It scores (7,8) on completion. Check every
job, ordinal, dispatch tag and direct signed count. B becomes ready
after A's fifth publication and runs eighth. At 12 both jobs have
published eight and four windows respectively. Ordinary dynamic
service continues B for one more, fixed four for two. Yield serves A
next under either rule.

Flip bit zero of the private count on attempts 5, 6, 12, 13, 28 and 29
(one-based). A clean pair retry published once in all 24 cases.
Flipping bit one of the original count on retry instead stopped all
24, with both ordered prefixes, full slot keys and (0,15) preserved.
Stops at 1 and 32 and veto recovery at 32 also passed on every route.
Denied live scratch, low fuel, malformed source, wrong immediate,
wrong intent, trailing byte, stale revision, 511 credit and 15 or 17 frames.

Compare learning with fixed rolling on both jobs (RR) **within each
row**. The eight-request history trains, runs the six stops in order,
then recovers on attempt 13. The clean p control starts separately
from trained scores. Report illustrative units / modeled body words.

| Grants | Yield at 12 | History learned | History RR | Clean p learned | Clean p RR |
| --- | --- | ---: | ---: | ---: | ---: |
| Dynamic | No | 18352 / 718 | 14768 / 434 | 3799 / 158 | 2565 / 61 |
| Dynamic | Yes | 18216 / 711 | 14706 / 433 | 3786 / 158 | 2552 / 61 |
| Four | No | 18150 / 718 | 14566 / 434 | 3755 / 158 | 2521 / 61 |
| Four | Yes | 18078 / 711 | 14568 / 433 | 3758 / 158 | 2524 / 61 |

Use [recovery rates](RecompileRV64CountRecovery.md) including discarded
work, validation, reuse, checks and installs. Replace dispatch 5 with
2 per reached ticket for poll and readiness, 1 per released window,
3 per new grant, 2 extra per dynamic grant and 4 per job change from A.
Pay both setups, both source checks at 12 each and 4 per submitted frame
for validation and shape even after early failure. Learning adds 6 per
request and 2 per completed score pair. `break_even` cancels shared
costs on identical tickets and marks. The stale B score selects compact
rescans. Learning loses 3,584 units without yield and 3,510 with yield.
Repeated cold histories cannot repay additional acquisition costs.

## Boundary and handoff

Two QEMU 10.2.1 offline boots matched 63 and 56 a0/a1 pairs on the
dynamic failure at 13, ordinary and yield respectively. The script
checks each input, encoding, fuel and result before loading fixed blocks.
Lean handles scheduling and fault substitution. Trust immutable metadata,
reliable checks, private numeric faults only and serialized atomic
publication. No guest scheduler proof, OS isolation, model run, timing,
energy, image, peak RAM or total guest instruction measurement.

Next compare the fixed-four trace with guest stores around disable,
failed probe and revert at 12, 14 and 16. Include cache clearing and
reseed before pricing the lifecycle. Product can display denial,
terminal prefixes and completed scores separately. Report the RR win
only for this tariff and workload.

## Reproduction

Lean 4.36.0 targeted checks passed. Full gate belongs to the supervisor.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64PredicateStaged
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64PredicateStaged.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64PredicateStaged.lean
lake env lean -DwarningAsError=true tests/RecompileRV64PredicateStaged.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateStaged.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateStaged.lean blocks | python3 -c "$(sed -n '/^mask = /,/^cases = /p' spec/RecompileRV64.md | sed '$d'; sed -n '/^```python$/,/^```$/p' spec/RecompileRV64PredicateStaged.md | sed '1d;$d')"
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateInterleave.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Fair.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Use the [RV64 register dumper](RecompileRV64.md) with no NIC or firmware.

```python
import json, struct, subprocess, sys

if not __debug__:
    raise RuntimeError("enable assertions")
rows = [json.loads(line) for line in sys.stdin]
assert len(rows) == 63 + 56
a = [-128,-2,0,6,6,-7,1,5,7,8,9,127,7,8,12,10]
b = [7,9,6,-1,0,10,8,7,-8,6,2,0,6,-128,-3,9]
common = a[:14] + b[:8] + [a[14]] + b[2:10] + b[4:12] + b[6:14]
pair = struct.pack('<II', 0x00700593, 0x00b52533)
single = struct.pack('<I', 0x00752513)
for batch, xs in [(rows[:63], common + b[8:] + b[8:]),
                  (rows[63:], common + [a[15]] + a[8:])]:
    assert len(batch) == len(xs)
    cases = []
    for i, (x, block, fuel, v, t, k) in enumerate(batch):
        retry = i >= len(xs) - 8
        assert xs[i] == x and bytes(block) == (pair if retry else single)
        assert (fuel,v,t,k) == (2 if retry else 1, int(x <= 6), 7 if retry else 100, 0)
        cases.append((x,block,v,t))
    replay(cases)
    print(len(cases), 'register pairs matched')
```
