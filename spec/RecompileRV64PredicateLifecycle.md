# Volatile rolling cache lifecycle for RV64 COUNT_LT 7

2026-12-16 · Can rolling reuse cross a disable, a rejected enable and
a revert without exposing a stale window or advancing an interrupted
dispatch? Predict four uncached publications, two independent full seeds
after revert and a loss against continuous rolling on profile p.

## Primary evidence checked 2026-12-16

- [Zephyr Settings handlers](https://docs.zephyrproject.org/latest/services/storage/settings/index.html#handlers)
  load individual values through `h_set`. A later `h_commit` can apply
  dependent settings together. Priorities order callbacks. Here a
  successful publication gates both queues' policy change. Callback
  ordering alone would permit one queue to retain stale bits.
- [MCUboot swap types](https://docs.mcuboot.com/design.html#boot-swap-types)
  distinguish test activation with confirmation, revert on the next boot
  if unconfirmed, and permanent activation without that recovery path.
  Keep one known undo target and reject an unconfirmed change before use.
  This volatile controller has neither image swaps nor reset persistence.
- [PostgreSQL 18 moving aggregates](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  can restart a frame when inversion fails. Adopt cold recomputation
  after invalidation. Matching a policy ID or aggregate alone cannot
  establish the ordered state needed by the next inverse.

## Executable contract and proof boundary

Use `Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged.Lifecycle.replayLifecycle`.
[Staged preflight and scheduling](RecompileRV64PredicateStaged.md)
are unchanged. The immutable caller supplies two 16-window queues,
512 body words each and the pinned fixed-four yield schedule. The only
proposal is the nine source bytes `1:i32:x<7`. Use signed i32 samples
sign-extended in a0, dead a1 and fresh original pair at fuel two or
single at one. Denial preserves scores and emits no receipt.

Start both queues rolling with empty slots. Count only successful
installations. The audit records the mode used and both slots **after**
the control event. A paused bank has no slots and exactly one possible
undo target. No data can request a different policy or an arbitrary probe.

| After publication | Effect before next poll |
| --- | --- |
| 12, A8 B4 | Discard both slots and selectors. Use compact full scans without saving drafts. |
| 14, A10 B4 | Reject the private diagnostic. Keep the paused bank and its undo target. |
| 16, A10 B6 | Confirm rolling and consume undo. Start empty on both jobs. |
| 17 and 19, clean | A then B recheck on eight samples before either job can slide again. |

The bounded diagnostic rechecks the exact original through `recompile`,
runs the single on 7 and 6, then advances eight true bits by two.
The injected reversal and correct order both give seven. Their last
two bits are 10 and 01 respectively. Checking just the sum would enable
the wrong trial. Neither trial publishes a count or seeds the application.

- `clock` derives the control sequence from installations. `controls` and
  `confirmed` establish the two probe outcomes and the source and target
  contracts via `RV64.recompile_sound`. The
  [count recovery proof](RecompileRV64CountRecovery.md) uses that same
  theorem through adaptive execution. `fresh`, `preserved`, `reseed` and
  `checked_seed` require current snapshots and ready selectors. From
  empty, a retained seed needs credit and exactly one fresh check.
- `terminal` retains the incoming bank and emits no control. `lockstep`
  and `publication` preserve the signed marks, retry flags, tickets,
  wait audit, first terminal refusal and score decision against the
  staged oracle for arbitrary admitted queues. `job_bounds` gives 16
  attempts, 256 application calls, 16 selector checks and 512 body words
  per job including retry work. Two separate diagnostic reservations add
  at most two validations and four single-word calls. Allow two 263-bit
  logical slots, a mode bit, eight score bits, 12 bytes of block code,
  plus private drafts, queues, counters, audit and caller space. Only
  scores survive a request. The scores do not control this policy.

Trust truthful funding and liveness, immutable checked data, reliable
metadata, bit state and oracle, serialized atomic publication and
private numeric faults only. No concurrent, crash or hardware security
guarantee. The mode schedule follows the transition sites inspected in
runtime revision `b0d42dbd`. Its guest probe exercises additional cases
and perturbs the stride-two count. This Lean experiment targets equal
counts with distinct bits and drops a cold retry's reusable seed.
Guest control flow, stores, probe implementation and cost are unproved.

## Offline findings

Train once on m using staged replay to obtain (0,15), then reset to that
same pair for each p comparison. Check the independent job string, tags,
signed sample recounts, both full keys, ordered bits, selector, block
bytes, fuel and registers on every reached step. Scores become (7,8)
only on completion. All eight single faults recovered once and all eight
double faults stopped before publication at tickets 12, 13, 14, 15,
16, 17, 19 and 32. Eight denials covered malformed original, live a1,
short fuel, wrong immediate, wrong intent, trailing byte, budget 511 and
stale revision. No validation credit at 17 forces the authorized pairs
and leaves A empty until its next check.

Compare identical p tickets and marks across policies. Exclude the shared
m setup, internal score reporting and management telemetry from the
application observation. Charge their p work where performed. Cells are
illustrative units / predicate body instructions including diagnostics.

| p control | Lifecycle | Fixed rolling | Fixed compact |
| --- | ---: | ---: | ---: |
| Clean | 3186 / 102 | 2524 / 61 | 4994 / 256 |
| No validation credit at 17 | 3334 / 116 | 2524 / 61 | 4994 / 256 |
| Recover at 17 | 3470 / 124 | 2724 / 77 | 5194 / 272 |
| Stop at 17 | 2261 / 89 | 1706 / 54 | 2940 / 152 |
| Stop at 32 | 3377 / 118 | 2717 / 77 | 5187 / 272 |

Use staged pricing with its preflight, grants, releases, switches,
discarded work, checks, reuse, retries and reseed calls. Price actual
reports at compact rates plus 10 for each active rolling lookup. Add
one per reached policy poll, 4 for score preparation, 2 on completion
and one per management command. Charge 4 per cleared slot on disable
and revert. Each diagnostic costs 42 (validation 8, two calls with
folds 26, shifts 6, comparison 2), plus 3 on refusal. `break_even`
cancels the common application charges. Lifecycle loses 662 units
against fixed rolling on clean p. No repetition of that cold comparison
repays further acquisition costs. Fixed rolling wins all 18 tested rows.
No optimality, latency or energy claim. No development model evaluation.

QEMU 10.2.1 matched 112 application a0/a1 pairs on recovery at 17,
including eight original retry pairs and the next full A reseed.
Only the predicate calls ran in QEMU. Diagnostics, fault substitution
and lifecycle ran in Lean. Runtime should next compare guest slot stores,
especially after retry, and measure whole instructions, image and peak
RAM. Product can show paused, rejected, restored and refused separately.
Report the fixed rolling win with this tariff and workload only.

## Reproduction

Lean 4.36.0 targeted checks passed. The supervisor owns the full gate.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64PredicateLifecycle
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64PredicateLifecycle.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64PredicateLifecycle.lean
lake env lean -DwarningAsError=true tests/RecompileRV64PredicateLifecycle.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateLifecycle.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateLifecycle.lean blocks | python3 -c "$(sed -n '/^mask = /,/^cases = /p' spec/RecompileRV64.md | sed '$d'; sed -n '/^```python$/,/^```$/p' spec/RecompileRV64PredicateLifecycle.md | sed '1d;$d')"
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateStaged.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Use the [offline register dumper](RecompileRV64.md) with no NIC or firmware.

```python
import json, struct, subprocess, sys

if not __debug__:
    raise RuntimeError("enable assertions")
a = [-128,-2,0,6,6,-7,1,5,7,8,9,127,7,8,12,10,-3,4,7,-1,1,8,6,
     8,9,11,127,7,-5,6,0,-1,6,-128,7,10,5,4]
b = [7,9,6,-1,0,10,8,7,-8,6,2,0,6,-128,-3,9,7,11,10,8,8,5,127,
     -4,6,-1,5,0,-2,8,7,9,12,8,6,-7,127,-128]
pair = struct.pack('<II', 0x00700593, 0x00b52533)
single = struct.pack('<I', 0x00752513)
expected = []
for k, ch in enumerate("ABCDEFGabHcdIJefKLghMNijOPklmnop", 1):
    i = ord(ch.lower()) - ord("a")
    if ch.isupper():
        xs, pos, step = a, max(i,2*i-8), 1 if i <= 8 else 2
    else:
        xs, pos, step = b, min(2*i,i+8), 2 if i <= 8 else 1
    width = 8 if i == 0 or 13 <= k <= 19 else step
    expected.extend((x,single) for x in xs[pos+8-width:pos+8])
    if k == 17:
        expected.extend((x,pair) for x in xs[pos:pos+8])
rows = [json.loads(line) for line in sys.stdin]
assert len(rows) == len(expected) == 112
cases = []
for (x,block,fuel,v,t,left), (sample,code) in zip(rows,expected):
    assert x == sample and bytes(block) == code and fuel == len(code)//4
    assert (v,t,left) == (int(x < 7), 7 if code == pair else 100, 0)
    cases.append((x,block,v,t))
replay(cases)
print(len(cases), "register pairs matched")
```
