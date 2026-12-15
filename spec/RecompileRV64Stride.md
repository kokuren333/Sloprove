# Stride-two RV64 alert windows · 2026-12-15

Can the service remove two contributions and insert two after a pause,
even if its last funded update is vetoed? Predict one exact publication
with ten private calls on that hit. Predict that a changed overlap makes
compact recount cheaper, and test whether two subsequent hits repay the
miss. Keep the [FAIR 2 scheduler](RecompileRV64Fair.md) unchanged.

## Evidence checked 2026-12-15

* [pandas 2.2.3 roll_sum, lines 130–164](https://raw.githubusercontent.com/pandas-dev/pandas/v2.2.3/pandas/_libs/window/aggregations.pyx)
  checks monotonic bounds, rebuilds on disjoint frames and loops over
  all removals before additions. Use one two-out, two-in draft.
  Two public stride-one steps would emit an unrequested middle count.
  The array index alone cannot authenticate a new input buffer.
* [PostgreSQL 18.0 WindowAgg, lines 723–838](https://raw.githubusercontent.com/postgres/postgres/REL_18_0/src/backend/executor/nodeWindowAgg.c)
  marks restarts on missing inverse, disjoint frames and failed removal.
  A shared context can require additional restarts. Here a single slot
  is invalidated for reuse on any continuity miss. Rebuild from eight
  original calls without carrying the old selector into the new slot.
  Neither source covers our fuel, veto or publication contract.
* [pandas issue 72910, December 2026](https://github.com/pandas-dev/pandas/issues/72910)
  reports residual error in rolling variance after several removals.
  The report was read, not reproduced. Do not generalize exact subtraction
  to floating point. Compare every successor after reseeding to a fresh sum.

## Executable contract and proof

Start with an empty `Recompile.RV64.Adaptive.Rolling.Stride.Port`.
The serialized caller supplies one pending window in an empty port,
sets a trusted UInt8 whole-window balance and installs the result of
`poll` once. A zero balance preserves the entire port, even with work
pending. An empty poll consumes nothing. A funded nonempty poll consumes
one credit and clears pending, including on refusal. Reserve the full
retry before granting. Observe pending and balance independently.

Use the [rolling contract](RecompileRV64Rolling.md) for fresh private
signed i32 comparisons against 7. The caller pins source, liveness,
scratch, permission, veto, stream, cursor and samples. Only the proposed
block and assigned fuel are untrusted. Bound input before buffering.
Oversized payloads, unsupported source or source fuel other than two
produce no reports, publication or cache change. Short malformed offers,
wrong thresholds, wrong assigned fuel and live a1 preclude the single.
A rolling hit needs the eligible little-endian single at fuel one, same
stream, natural-number advance of two on UInt16 starts and equality
of all six shared i32 values. Even +1 misses here.

* `removal` proves no truncating subtraction and 0–6 remaining.
  `advance_eq_recount` proves the first insertion stays within 7 and
  the second within 8, with all eight contribution bits in order.
  `draft_exact` uses `Adaptive.step_sound` through `RV64.recompile_sound`
  on both new calls. The full-scan branch uses the earlier rolling proofs.
  `installed` and `run_sound` certify exact counts and reuse from a safe
  cache across arbitrary finite sequences of funded requests.
* `pause`, `funded` and `final_credit_veto` cover suspension, exact debit,
  no intermediate publication, one cold pair retry and an empty port.
  The retry disables further offers, validation and veto. Its eight blocks
  follow from `Rolling.recovery_blocks`. `reseed_blocks` proves eight
  originals on a populated miss and sixteen with veto. All paths use
  at most 16 reports, 32 RV64 body words and one validation, zero
  validations without permission. Reuse of a prior certificate is allowed.
* Trust the caller to keep the cache private, input immutable per poll,
  authorization accurate and installation atomic. Excludes interrupts,
  externally observable intermediate calls or timing, arbitrary traps,
  crashes, post-publication retry, concurrent writers and physical boot.
  The immutable block checker, VM and proof kernel are unchanged.

## Experiment

Lean 4.36.0 targeted commands, with the supervisor responsible for the
full uncached gate.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Stride
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Stride.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Stride.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Stride.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Stride.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Width eight, starts 0 and 2 on [6,6,7,7,7,7,7,7,6,7]. Pause with the
second pending, fund one window, then poll again after drain. Clean and
veto both publish [2,1]. Changing the first shared 7 to 6 only in the
new buffer gives [2,2]. Blind reuse would give 1. Extend at 4 and 6
with [INT32_MIN,INT32_MAX] then [−1,6]. The changed sample departs
before start 4. All 24 rows matched signed arithmetic and encoded AxiomVM
(three slots, six fuel per sample). Guards also mutate each overlap
position independently, test stream, gap, wrap, last legal cursor,
counts 0 and 8, validation denial, malformed inputs, maximum credit
and veto on a miss.

Use the previous illustrative tariff. Setup 4, body word 10, per-call
dispatch 2, check 8, reuse 2, fold 1, window attempt 3, rolling probe
10 including stream, cursor and overlap checks even on cold start,
two shifts at 3 each on a hit, publication and installation 4,
recovery 5 plus retry attempt and all reports including discarded work.
Add 1 per poll including funding check, pause and final empty poll.
Fixed compact and fixed rolling request immediate validation. Adaptive
delays until warm. Every policy has the same publication and cache interface.

| Trace | Counts | Pair | Compact | Fixed rolling | Adaptive |
|---|---|---:|---:|---:|---:|
| Clean | 2,1 | 32 / 390 | 16 / 268 | 10 / 204 | 11 / 212 |
| Final veto | 2,1 | 48 / 582 | 32 / 460 | 26 / 396 | 27 / 404 |
| Changed | 2,2 | 32 / 390 | 16 / 268 | 24 / 352 | 25 / 360 |
| Changed + one hit | 2,2,2 | 48 / 582 | 24 / 396 | 26 / 412 | 28 / 428 |
| Changed + two hits | 2,2,2,4 | 64 / 774 | 32 / 524 | 28 / 466 | 30 / 482 |
| Veto + one hit | 2,1,2 | 64 / 774 | 40 / 594 | 28 / 456 | 30 / 472 |

Cells give body words / modeled total units. `break_even` compares
overhead against saved word charges at equal poll cost. One clean hit
pays for probing. After a mismatch fixed rolling trails compact by 84,
then 16, then leads by 58. Adaptive also needs two hits and **loses to
the best fixed policy on all six traces**. Final veto adds 192 units.
No claim of optimality, measured speedup or lifetime savings.

**Runtime handoff.** Replay these polls with the same admission checks
in isolated QEMU. Measure all retired instructions, especially comparison
of six raw samples. Body storage is 8 bytes pair only or 12 with the
single. Full linked image remains unknown. One occupied cache has 262
logical bits plus presence. Reserve separately for a private draft,
one pending window, balance, receipts, retry and stack. Peak RAM and
static placement remain unknown. Offline lists grow with trace length.
Host preparation, lifetime costs, latency and energy remain unpriced.

**Product and reporting.** Surface pending, credit, recovery and final
count separately. Retain compact and fixed rolling controls and the
adaptive loss. No model, guest execution or deployment in this experiment.
