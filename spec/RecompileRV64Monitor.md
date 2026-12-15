# Four-of-eight signed RV64 budget monitor

2026-12-15 · Can an ordered batch decide whether at least four samples
are below 7, skip a redundant suffix safely and beat the best fixed
policy? Predict 4, 8 and 5 calls on the three rows below. The hypothesis
that adaptive block selection can pay for itself against both controls
fails for every nonnegative tariff in this model.

## Evidence checked 2026-12-15

- [PostgreSQL 18 §9.24.1](https://www.postgresql.org/docs/18/functions-subquery.html)
  describes stopping EXISTS once there is a row and warns that effects
  may be unpredictable. Allow skipping only pure calls. Admit even the
  skipped suffix and publish once outside the scan. SQL supplies no RV64
  fuel or failure guarantee.
- [Elasticsearch 8.19, Track total hits](https://www.elastic.co/guide/en/elasticsearch/reference/8.19/search-your-data.html)
  distinguishes exact totals from lower bounds when counting is capped.
  A fourth hit proves the alarm but cannot justify publishing four as the
  exact count. Keep the earlier count service intact. A fifth miss proves
  the opposite result because this batch has exactly eight inputs.
- [Non-Adaptive Evaluation of k-of-n Functions, APPROX/RANDOM 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2025.26)
  studies expected test cost with independent variables of known
  probabilities. Its tight gap of two concerns adaptive test ordering.
  Here the caller fixes order, costs include control work and the
  selector changes the block for a given test. No distribution, test
  reordering or expected gain is assumed.

## Replay and proof boundary

Call `Recompile.RV64.Predicate.Monitor.run policy state bytes requests`.
Start cold and carry only the returned selector between batches. The
caller pins the alarm, policy, immutable samples, budgets, scratch
liveness and vetoes. Only the [versioned predicate](RecompileRV64Predicate.md)
is proposal data. Require exactly eight fresh signed i32 inputs,
`1:i32:x<7`, the exact little-endian pair at fuel two, dead a1 and
single offer at fuel one throughout. Both batch length checks inspect
at most nine cells each. No valid prefix can authorize a bad tail.

`run_exact` and `exact_count` prove the single Boolean response against
signed filtering and the existing full replay. `refused` covers the
unchanged selector and absent response. Full and early use the checked
single unless vetoed. Adaptive uses [Adaptive.step](RecompileRV64Adaptive.md)
and its proof through `RV64.recompile_sound`. No credit means no new
validation. A visited veto cancels preparation before one reference
execution and clears the adaptive selector. A skipped call cannot
trigger a veto. The returned block observation must be a bit with zero
spare fuel. There is no credit transfer from the skipped suffix.

`audit` is private telemetry for offline checks. `call` and `scan` are
workers under the admission precondition. Only the alarm is an application
effect. Exposing per-sample results, requiring constant time, invoking
devices or treating vetoes as asynchronous revocations would change this
contract. Assume bounded buffers before Lean lists, correct sign extension,
liveness and serialized fresh entry under the [block model](RecompileRV64.md).
No proof of host parsing, ABI glue, isolation, interrupts, hardware traps,
crash recovery or post-publication rollback.

## Reproduction and result

Targeted checks passed on Lean 4.36.0.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Monitor
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Monitor.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Monitor.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Monitor.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Monitor.lean
~~~

All three policies see the same ordered batches. Adaptive starts cold
and remains hot after the first row. Full visits eight samples per row.
Early and adaptive visit the same prefix. The last three columns are
illustrative total units including admission and publication.

| Samples | Alarm | Prefix calls | Full | Early | Adaptive |
|---|---|---:|---:|---:|---:|
| 6 6 6 6 7 7 7 7 | true | 4 | 114 | 76 | 102 |
| 7 7 7 7 6 6 6 6 | true | 8 | 114 | 130 | 154 |
| 7 7 7 7 7 6 6 6 | false | 5 | 114 | 90 | 105 |
| Total | | 17 | 342 | 296 | 361 |

Charge setup 4, entire admission 12 and publication 2 per accepted
batch. Each visit costs dispatch and accumulation 2, each body word 10,
each visited veto recovery 5. Each early guard costs 2 before a call
or on a nonempty skipped suffix. Adaptive adds selection 1 per visit,
validation 8 or reuse 2 even if vetoed. Refusal incurs checking work
outside these accepted-batch comparisons.

`break_even` requires skipped dispatch and body charges plus any skipped
veto recovery to exceed all guards and selector premiums. On a clean
batch with these prices fixed early wins at six visits or fewer and
loses at seven or eight. `fixed_floor` rules out a strict adaptive win
over fixed early under the shared charges. `bounds` and `worst_calls`
give an exact worst case of eight predicate calls within these three
policies. At most sixteen body words execute. Both bodies occupy twelve
bytes together. The logical selector ranges from zero through two and
the offline trace has at most eight events. Total image, stack, peak
RAM, actual instructions outside the blocks, latency and energy are
unknown. No model or QEMU run here.

The fixture checked all 256 patterns of 6 and 7, signed extremes and
the encoded VM against the pair. Twelve refusals per policy retained a
hot unfunded retry, including malformed last bytes, wrong threshold,
live scratch, fuel and length errors. Vetoing the fourth hit from hot
gave 129/91/103 with one final pair and a cold selector. Vetoing only
the skipped last sample gave 129/76/88. Validation veto and missing
credit were checked separately.

Runtime should measure full and early on both orderings, count actual
publications and include the whole image and RAM reservation. Product
should keep a distinct Boolean service. Report the adaptive loss with
the fixed comparison. Revisit selection when choosing between full and
early across batches can save guard work at a measured switching cost.
