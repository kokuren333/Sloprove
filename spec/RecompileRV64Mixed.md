# Mixed strides across two FAIR 2 queues · 2026-12-15

Can a job skip up to three starts per update without publishing a middle
count or losing the peer's wait on a reset? Predict exact single publication
even with a final veto. Predict fixed rolling beats compact after a single
changed overlap but loses if every successor changes.

## Evidence checked 2026-12-15

* [pandas 2.2.3 roll_sum, lines 130–164](https://raw.githubusercontent.com/pandas-dev/pandas/v2.2.3/pandas/_libs/window/aggregations.pyx)
  rebuilds for disjoint or nonmonotone bounds and otherwise removes a
  range before adding another. Use one suffix per requested start. Its
  shared input array and compensated floats give no guarantee for replaced
  buffers. Check all shared i32 values and subtract exact integer bits.
* [PostgreSQL 18.0 WindowAgg, lines 774–838](https://raw.githubusercontent.com/postgres/postgres/REL_18_0/src/backend/executor/nodeWindowAgg.c)
  marks failed inverse transitions for restart. Aggregates sharing a
  context restart together. Use independent slots and preserve the other
  FIFO even if the two stream IDs coincide.
* [Spark Streaming 3.5.5, lines 490–506](https://spark.apache.org/docs/3.5.5/streaming-programming-guide.html)
  uses keyed addition and subtraction for a 30-second count advancing by
  ten seconds. In contrast, [Spark SQL 3.5.5 SlidingWindowFunctionFrame.write, lines 426–455](https://raw.githubusercontent.com/apache/spark/v3.5.5/sql/core/src/main/scala/org/apache/spark/sql/execution/window/WindowFunctionFrame.scala)
  updates membership incrementally but initializes and scans the changed
  buffer. Retain compact recount as a fixed competitor. Neither approach
  supplies a fuel budget, veto protocol or guest instruction estimate.

## Executable contract and proofs

Use `Recompile.RV64.Adaptive.Schedule.Resume.Fair.mixedTick` from empty
`System`, fixed mode and immutable `Table`. Keep the returned state once.
Use [FAIR admission](RecompileRV64Fair.md) before enqueue. Each poll funds
an entire attempt plus recovery. A pause keeps both caches and the current
grant. Suspension clears only the named job's cache and selector. It leaves
that FIFO ready, with automatic reseeding on its next service. No blocked
queue or explicit wake command. The original FAIR executor is unchanged.

* `Rolling.Stride.distance_exact` requires current eligibility, same stream,
  positive nonwrapping UInt16 advance d in 1–3 and equality of 8−d raw
  samples. `extend_exact` proves exact removal, remaining count ≤ 8−d
  and ordered contributions after insertion. `mixed_hit` charges d calls
  plus eight on veto. Multiple visible stride-one updates would distort
  both FIFO ordinals and wait.
* `mixed_reseed` forces eight original blocks on a populated rolling
  miss. `veto_recount` proves no trial publication, one recovered count
  and installation of the original recount's slot. `mixed_installed`
  uses the signed [RV64 contract](RecompileRV64Adaptive.md) through
  `step_sound` and `RV64.recompile_sound`. Fresh sign-extended i32 in a0,
  x < 7, little-endian pair at fuel two, exact single at one only for
  dead a1. An unsupported source or budget cannot form an admitted entry.
* `mixed_refines_global` preserves a stronger invariant across arbitrary
  finite interleavings. Each populated slot matches its own last accepted
  table entry, including the eight bits and count 0–8. The proof compares
  each grant with the earlier FAIR simulation. The executable runs only
  the chosen service. `mixed_wait` and `mixed_wait_two` give a tight bound
  of two intervening peer publications for a ready head. `mixed_budget`
  bounds both FIFO cursors together at 32. Each window uses ≤16 reports,
  ≤32 body words and at most one validation, zero without credit.

Trust serialized fresh calls, truthful liveness and funding, immutable
inputs, private cache ownership and atomic installation. Individual calls
and timing must be unobservable. Excludes crashes, external effects before
commit, concurrency, transport and guest boot. Two packed slots would
require 2 × (262 + 1 presence) bits under the [rolling layout](RecompileRV64Rolling.md).
Allow additional space for queues, input, draft, recovery and reports.
The pair and single together occupy 12 block bytes. Lean lists and offline
history are unpacked. Image, peak RAM, latency, energy, area, total guest
instructions and lifetime costs are unknown.

## Reproduction and bounded results

Lean 4.36.0 targeted checks passed.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Mixed
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Mixed.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Mixed.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Mixed.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Mixed.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Release four A starts [0,1,3,6] and four B starts [0,3,5,6] before
service. Poll A,A,B, suspend A at outstanding wait one, pause, then poll
B,A,A,B,B and once after drain. Maximum release-to-completion age in
publications is six for A and eight for B, including each job's own
publication. Test with and without veto of B's last update. All 24 traces
matched signed arithmetic and encoded AxiomVM at three slots and fuel six
per input. Clean counts were [8,7,2,4,5,2,5,6]. Changing B's first shared
7 to 6 at start 3 raised only the fourth publication to 5. Blind reuse
would still give 4. The all-changed case flips the first sample's predicate
on every successor. Guards cover all 18 overlap positions with unchanged
predicate, cursor limits, stream mismatch, live scratch, wrong threshold,
malformed and oversized bytes, low fuel, denied checks, 0 and 8, recovery
and revalidation after veto.

Use the [FAIR tariff](RecompileRV64Fair.md) for every mode. Charge two
setups at 4, 10 per body word, 2 per call, 8 per validation, 2 per reuse,
1 per fold, 3 per attempt, 10 per rolling probe, 3 per shifted sample,
4 per installation or clear, 5 per recovery plus all discarded and retry
work. Charge 1 per command, 1 per serviced readiness sample, 5 per new
FAIR dispatch including depth and 4 per switch. Cells give body words /
modeled total units. Pair and compact retain the same slot interface.

| Input | Pair | Compact | Fixed rolling | Delayed validation |
| --- | ---: | ---: | ---: | ---: |
| Clean | 128 / 1599 | 64 / 1105 | 34 / 765 | 37 / 789 |
| Clean, veto | 144 / 1791 | 80 / 1297 | 50 / 957 | 53 / 981 |
| One change | 128 / 1599 | 64 / 1105 | 47 / 901 | 51 / 933 |
| One change, veto | 144 / 1791 | 80 / 1297 | 63 / 1093 | 67 / 1125 |
| All changed | 128 / 1599 | 64 / 1105 | 104 / 1505 | 107 / 1529 |
| All changed, veto | 144 / 1791 | 80 / 1297 | 120 / 1697 | 123 / 1721 |

On the one-change trace fixed rolling trails compact 566 to 564 after
four publications and 720 to 708 after five. A stride-three hit restores
the lead at six, 793 to 837. Delaying validation loses to the best fixed
policy on all six traces. No repeated identical cold replay repays this
loss. Veto costs 192 extra units. No optimality or measured speed claim.
No model trial.

**Handoff.** Runtime can replay the same arrivals and compare both slots,
recovery flags, instruction counts and memory against both fixed policies.
Product can show suspension separately from pause and report the six-step
crossover. Keep the all-changed loss visible in public comparisons.
Next test a bounded per-job choice between recount and reuse on changing
continuity, charging the decision itself against the better fixed deployment.
