# Two cooperative RV64 alert streams · 2026-12-15

Can a depth-based change of rotation reduce charged work over the best fixed
rotation while each pending task waits at most three peer quanta? Prediction
for three 32-call bursts with reversed skew then a tie was fewer task changes
and a lower total. **Both predictions failed.** Keep the fixed comparator.

## Design evidence checked 2026-12-15

- [Zephyr scheduling, Cooperative Time Slicing](https://docs.zephyrproject.org/latest/kernel/services/scheduling/index.html#cooperative-time-slicing)
  describes the delay caused by long cooperative computations and how yield
  lets ready peers of equal or higher priority proceed. Use a returning
  fresh call as one quantum. Yield by itself cannot bound elapsed time.
- [Linux sched_ext, Overview](https://docs.kernel.org/scheduler/sched-ext.html)
  allows dynamic activation and restores the default on errors or stalls.
  Retain a visible reset to equal rotation. Reject arbitrary scheduler code
  and assume no kernel watchdog. A nonreturning task is outside the model.
- [Understanding Host Network Stack Latency, SIGCOMM 2026, abstract](https://www.cs.cornell.edu/~ragarwal/pubs/understanding-latency.pdf#page=1)
  reports CPU accounting errors and limits of runtime as a fairness measure.
  Count completed opportunities and task changes separately. Host networking
  measurements cannot price a guest quantum or imply equal CPU time.

## Interface and proof boundary

In `Recompile.RV64.Adaptive.Schedule`, call `respond` on two sealed FIFO
queues, the previous control (initially empty), a typed offer and caller-owned
credit and veto bits. At most 32 requests combined. A capacity check inspects
at most 33 cells per queue, with a separate bounded observation for intent.
An oversized burst yields no frame, no dispatch and no state to install.
Bound buffers before decoding. Only the three UInt8 fields of the policy
offer are external data. No wire parser or code loading.

| Version, A, B | Slots while both ready | Pinned intent |
|---|---|---|
| 1,1,1 | ABAB | equal queue lengths |
| 1,3,1 | ABAA | more A |
| 1,1,3 | ABBB | more B |

The guest derives intent from the admitted depths independently of the offer.
The deterministic proposer uses the same rule. The fixed comparators pin
one of the same rotations for the entire experiment. All obey the same hard
service contract. Cross-task ordering may vary. Only per-task FIFO results,
refusals and bounded service are required across policies. Control events are
visible telemetry.

`transition` stages without switching. Enable checks the slot against current
intent. Disable retains it, revert restores the built-in default and clears
it. Keep checks the running choice. `respond` uses one add and at most one
enable before any dispatch. A bad offer, missing credit or veto clears both
overrides and produces exactly the equal schedule on the same queues
(`update_eq`, `response`). Never retry externally visible effects.

Each burst drains before another can start. The first two slots reserve A
and B. Empty queues relinquish all remaining slots. `service` proves both
FIFO projections, length and the three-peer bound on **every suffix** with
pending work, assuming dispatch continues and quanta return. A request can
also wait behind earlier requests in its own queue. `budgets` bounds reports,
task changes and each successful count by 32 and exported block fuel by 64.
Keep one active policy, one optional staged policy and the shared bounded
[Adaptive state](RecompileRV64Adaptive.md). Offline logs scale with replay.

Dispatch the tagged requests through `Adaptive.step`, carrying only its next
state across fresh calls. `publish` models one tagged observation per request.
`publication` uses `step_sound` and hence RV64 `recompile_sound`. The exact
little-endian pair at fuel 2 can become the single at 1 with dead a1.
For sign-extended i32 input preserve output a0, live a1, spare fuel and refusal. No execution of
an invalid source. `count_lt` proves each projected count equals the number
of signed inputs below seven, or none if any source or fuel is invalid.
This is pure observation accounting. Caller liveness, immutable blocks,
transport, physical publication, timer interrupts, in-flight arrivals,
post-effect faults and guest implementation remain outside the proof.

## Bounded experiment

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Schedule
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Schedule.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Schedule.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Schedule.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Schedule.lean
~~~

Lean 4.36.0 passed. A and B receive (24,8), (8,24), (16,16) simultaneous
arrivals at successive boundaries. The fixture includes both i32 extremes,
6 and 7. Every row completed 96 calls with counts **15 and 12**. Checked
FIFO inputs, signed arithmetic, encoded AxiomVM at three slots and six fuel,
both RV64 block executions and the actual selector. Separate controls cover
empty, 32 and 33 requests, stale staging, wrong version, wrong intent,
zero and excessive weights, both credit limits, policy veto, live scratch,
wrong threshold, low fuel, truncated pair and a late block veto.

Illustrative units only. Scheduler charge is 3 per dispatch including common
queue handling and publication, 4 per task change including between bursts,
2 per adaptive observation, 1 per control event plus 5 validation, 3 activation,
1 reuse or 6 recovery as applicable. A veto retains activation and adds recovery.
Use the prior selector prices (setup, word, dispatch, validation, reuse,
recovery) = (4,10,2,8,2,5). Pair executes 192 words. Static compact executes
96 with one initial check on the immutable eligible stream. The selector
starts cold once, uses 97 words, checks once and reuses 94 times. Static
totals omit per-call selection. No static compact fallback on invalid work.

| Rotation | Peak peer wait | Changes | Scheduler | With pair | With compact | With selector |
|---|---:|---:|---:|---:|---:|---:|
| Fixed 1:1 | 1 | 63 | 540 | 2460 | 1508 | 1902 |
| Fixed 3:1 | 3 | 35 | 428 | 2348 | 1396 | 1790 |
| Fixed 1:3 | 3 | 34 | 424 | 2344 | 1392 | 1786 |
| By demand | 3 | 63 | 576 | 2496 | 1544 | 1938 |
| By demand, second enable vetoed | 3 | 63 | 582 | 2502 | 1550 | 1944 |

Matching skew kept both queues busy together longer. Fixed 1:3 saved 29 changes
and 36 control units versus demand matching. Equal rotation retains a wait
advantage. `fixed_no_worse` proves the scheduler cost inequality at any
nonnegative prices given equal volume and no more fixed changes. No reuse
count amortizes this excess on identical repetitions at these prices.
`accounting` adds scheduler charges to the selector identity for the supplied
event log. Completeness of instrumentation and the table are tested.
No empirical timing, model run, energy, area, image or RAM claim.

**Handoff.** Replay these bursts in isolated QEMU with the fixed compact
1:3 and equal controls. Compare consumed task tags, counts, refusal positions,
veto log, retired instructions including admission and recovery, image bytes
and peak RAM. Publish the loss alongside the wait tradeoff. Revisit adaptive
selection when a workload can change actual service costs.
