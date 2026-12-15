# FAIR 2 dispatch and global FIFO wait · 2026-12-15

Can one local wait counter enforce a global two-publication bound when
a peer arrives inside a grant and a window is retried? The prediction is that
a reset at dispatch handoff is safe, a reset on pause fails, and the
depth rule reduces waits at the limit compared with fixed four on the
32-window trace. Compare total charged work separately.

## Evidence checked 2026-12-15

- [Zephyr cooperative and preemptive time slicing](https://docs.zephyrproject.org/latest/kernel/services/scheduling/index.html#cooperative-time-slicing)
  lets a yielding thread run immediately if no eligible peer exists.
  Equal-priority time slices need not give equal CPU time. Prefer a
  ready peer at handoff and measure intervening publications only.
- [Linux v6.17 task_tick_rt, lines 2357–2386](https://raw.githubusercontent.com/torvalds/linux/v6.17/kernel/sched/rt.c)
  decrements the remaining SCHED_RR slice on ticks and replenishes it
  at expiry, checking for contention before requeueing. Retain unspent
  grants across pauses. Reject timer-driven rotation because a tick can
  interrupt private work and no clock exists in the block semantics.
- [Linux 6.17 NAPI datapath](https://docs.kernel.org/6.17/networking/napi.html#datapath-api)
  cannot encode both exact budget consumption and completion in the
  returned work count. Expose drained state independently of grant
  balance. Transmit exceptions and interrupt ownership do not transfer.

## Interface and proof boundary

Start `Recompile.RV64.Adaptive.Schedule.Resume.Fair.tick` with empty
`System`, a pinned quantum and an immutable table. The caller owns
the two FIFO streams, veto bits, source, liveness and check permissions.
Use `acceptWindow` on each [width-eight window](RecompileRV64Rolling.md).
Only indices 0–15 per stream are consulted from reset. Reject unsupported
source or fuel and oversized offers before admission. A malformed short
offer, wrong threshold or live a1 cannot authorize the single. Preserve
the exact signed i32 comparison against 7, little-endian pair at fuel 2,
single at 1 only with dead a1, and private fresh calls.

An arrival releases one next occurrence, saturating at 16. A funded poll
reserves one whole window including recovery. Otherwise pause. A nonempty
poll consumes one FIFO head. Tags 1, 2 and 4 start dispatches, 0 continues.
FAIR 2 grants 4, 1 or 2 at peer depths 0, 1 or greater. All policies
check readiness each window, hand off at exhaustion or two contested
publications, and skip an empty preferred FIFO after boundary arrivals.
Retain the returned system once. No receipt history is needed on guest.

* `local_refines_global` audits every ordinal and signed count against
  the table and reconstructs both ending cursors. The ghost wait resets
  on service or absence and increments once per ready peer publication.
  The dispatch counter equals the wait of the nonpreferred queue. At
  handoff that queue just ran. If the preferred queue is skipped, it
  was empty. Both cases justify a fresh zero. The newly preferred queue
  may still have global wait two.
* `late_arrival_bound` applies to any suffix with an initially ready
  head and no service to it. Prior wait plus suffix publications is at
  most two. `idle_iff` excludes empty polls while work is ready.
  `wait_two` witnesses equality after an arrival inside a grant and a
  pause. This closes the worst-case bound for this rule. It does not
  minimize waiting over policies or include earlier same-FIFO jobs.
* `retry_preserves_wait` discards the private draft without changing
  installed state. The recovered window contributes one publication,
  one cursor increment and one readiness sample. Both attempts remain
  charged. `publication_budget` bounds the trace at 32 publications.
  Each uses at most 16 reports, 32 body words and one block validation
  by the rolling proofs. The two installed caches each retain seven
  overlap samples, eight contributions, count, key and selector.
  Reserve additional space for the private draft, retry and table.

Assume serialized returning polls, immutable data, atomic installation
and no externally visible intermediate calls. No guarantee for missing
grants, elapsed time, concurrent writers, crashes, post-effect retries,
arbitrary table providers, transport, CLI or boot. The executable table
is a pure lookup abstraction. Bound input buffers before decoding.
The proof uses the verified rolling executor through RV64 recompile_sound.
It does not verify C, emitted scheduler instructions or a runtime image.

## Reproduction and result

Lean 4.36.0 passed the following targeted checks.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Fair
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Fair.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Fair.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Fair.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Fair.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

The short case releases four A windows and admits B before the fourth
A poll. With FAIR 2, vetoing A ordinal 3 discards one slide and retries
eight originals. A publishes 5 once. B still has cursor zero, waits one
publication and runs immediately after pause. Controls cover no veto,
exact four-window drain, a seventeenth release, low fuel, malformed
source and offer, oversized offer, live a1 and threshold 8. A separate
earlier arrival followed by a pause at wait one exposes the reset bug.
Clearing local wait permits three A publications while B is ready.

Checked the scheduling loop and signed samples in runtime revision
`f014821`, file `runtime/queues.h`. Release (A,B) increments (8,0),
(0,4), (8,8), (0,4) after 0, 5, 12, 28 publications. Veto A ordinal 15
in the recovery case. All 16 rows matched FIFO indices, independent
release-based waits, direct signed arithmetic and encoded AxiomVM
(three slots, six fuel per sample). Dispatch and switch totals and
wait statistics agree with that revision's published replay. It
recounts each window. Here every policy uses two rolling caches.

Use the [rolling tariff](RecompileRV64Rolling.md) with setup for each
selector. Add 1 per command including arrival and pause, 1 per readiness
sample, 3 per new dispatch, 4 per task change and 2 per FAIR depth
observation at grant selection. The short and full cases charge 19 and
46 body words clean, 35 and 62 with veto. Both check twice, with 17 and
44 selector reuses respectively. Recovery adds 192 units including
discarded work relative to the same clean trace. Illustrative totals
include the selector, checking, probing, folding and installation.

| Quantum | Short clean / veto | Full clean / veto | Full dispatches / changes | Peak / waits at two |
| --- | ---: | ---: | ---: | ---: |
| Fixed 1 | 438 / 630 | 1628 / 1820 | 32 / 23 | 1 / 0 |
| Fixed 2 | 428 / 620 | 1532 / 1724 | 16 / 11 | 2 / 9 |
| Fixed 4 | 425 / 617 | 1523 / 1715 | 13 / 11 | 2 / 9 |
| FAIR 2 | 429 / 621 | 1567 / 1759 | 15 / 13 | 2 / 7 |

FAIR 2 loses 4 and 44 units to fixed four. The full premium is two
extra dispatches, two extra switches and 15 depth observations. Two
fewer waits reach the limit. No number of identical cold repetitions
repays the premium. No cost optimality, guest timing or model result.
Lifecycle, host work, image, peak RAM, energy and area remain unpriced.

**Handoff.** Runtime can compare each tag, ordinal, count and recovery
flag on the same releases, then measure retired instructions, image
and RAM with both rolling slots and the fixed-four control. Product
can distinguish pause, drain and retry in replay. Report the wait
tradeoff alongside the loss. Next check whether selective suspension
on discontinuous streams preserves cache validity through resumption.
