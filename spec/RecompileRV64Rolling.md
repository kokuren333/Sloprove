# Rolling RV64 COUNT_LT 7 with private recovery · 2026-12-15

Can one fresh comparison replace eight without trusting a cursor or
publishing a vetoed count? Predict exact signed counts, a cost crossover
by the second consecutive window, and a loss against compact recount
when both overlaps fail. Test whether delaying validation beats checking
at the first eligible sample.

## Evidence checked 2026-12-15

- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html)
  requires the inverse transition to reconstruct the remaining state
  exactly. Its floating-point counterexample rules out assuming subtraction
  always undoes addition. Use integer contributions 0 or 1 and prove the
  departing bit was included before subtracting. Recount on a miss.
- [SQLite §5, user-defined window functions](https://sqlite.org/windowfunctions.html)
  removes the oldest contribution with xInverse and preserves context
  across xValue. Its sumint example receives the departing value from the
  engine. Here the service retains the contribution history itself. Observe
  a private draft and install only at commit. Neither database specifies
  our late veto, scratch liveness or fuel.
- [General Incremental Sliding-Window Aggregation, VLDB 2015, pp. 8–9](https://hirzels.com/martin/papers/vldb15-chrprop-agg.pdf#page=9)
  reports aggregate-dependent crossover sizes and slowdowns on small
  windows. Keep a compact full scan as a competitor. Reject a general
  aggregation tree for this invertible eight-bit history. Its reported
  timings cannot price these RV64 blocks.

## Contract and proof boundary

Use `Recompile.RV64.Adaptive.Rolling.execute mode old window`. Start at
`none`, serialize calls and retain only `Outcome.next`. One slot holds a
UInt8 stream ID, UInt16 start cursor, seven i32 overlap values, eight
Boolean contributions, count 0–8 and the [selector](RecompileRV64Adaptive.md).
The typed window has seven leading samples and a final request. Its
source, scratch, liveness, per-sample fuel, offer and permission apply to
the whole window. Only the offer is untrusted. Bound buffers before
allocation. Never import a cache, draft or selector from a proposal.

* Observe one count or no publication on refusal for each request.
  Sign-extend each i32 to a0. The only source is the little-endian pair
  for signed x < 7 at fuel 2. Invalid bytes or fuel leave state untouched.
  The single at fuel 1 needs the exact offer and dead a1. Live a1 or bad
  offers use the original. Calls are private, pure and fresh. Skipping
  seven calls is excluded if individual calls or their timing are visible.
* `hit_iff` requires eligibility, matching stream, consecutive start in
  natural arithmetic and equality of all seven samples. Cursor wrap
  misses. Changing the first overlap value from 7 to 0 while keeping the
  cursor gives 4 where blind reuse gives 3. Keeping those samples costs
  224 logical bits beyond the contribution history.
* Pair and compact recount every time. Fixed rolling and adaptive try
  one incoming sample on a hit. Both force eight original calls on a
  populated-slot miss. Fixed compact and fixed rolling start warm and
  immediately request a check. Adaptive starts cold. All retain the
  selector across commits. No credit allows a certified hit or the pair.
* `staged` derives the exact history and count via `step_sound`,
  `RV64.recompile_sound` and `slide_eq_recount`. A late veto discards the
  whole staged slot, including the selector. `retry_exactly_once` and
  `recovery_blocks` cover one private retry from cold on eight originals,
  including the cost of discarded work. Install the retry once.
  `replay_sound` proves agreement per occurrence over arbitrary finite
  histories from a safe slot. Repeating an external request is a new
  occurrence. No concurrency, crash recovery or post-publication retry.
* At most one check per window, zero without permission. At most 16
  reports and 32 body words including recovery. Reserve the worst case
  before dispatch. The maximum packed payload for one occupied slot would
  use 262 bits (8 + 16 + 224 + 8 + 4 + 2), plus presence. Budget for
  installed and private slots, input and receipts separately. Lean lists
  are unpacked and offline replay grows with history. Pair body 8 bytes,
  pair plus single 12. Full image, stack, peak RAM, cycles, energy, area
  and guest instruction totals remain unknown.

## Reproduction and results

Lean 4.36.0 passed these targeted commands.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Rolling
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Rolling.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Rolling.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Rolling.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Rolling.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Adaptive.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Replay [INT32_MIN, 7, 6, INT32_MAX, 0, −1, 8, 7, 9, 6] at width eight.
Compare starts [0,1,2], then veto the middle window, then use starts
[0,3,2] on the same payloads without veto. All twelve rows matched the
encoded AxiomVM oracle (three slots, six fuel per sample) and signed
arithmetic with counts **4, 3, 4**. Additional guards cover 0 and 8,
changed overlap, stream, wrap, live scratch, truncated offer and source,
threshold 8, wrong assigned fuel, low and excess source fuel, withheld
credit, hot reuse, first-window veto and unchanged state before retry.

Use the previous selector tariff (setup 4, word 10, dispatch 2, validation
8, reuse 2, recovery 5). Add 3 per window attempt, 10 per rolling probe
including cold starts, 4 per publication and installation, 3 per shift
and 1 per folded report. A window veto pays recovery once plus another
attempt and all retry work. All variants use the same reporting interface
and install the same cache fields. Each cell lists **body words / total
modeled units**. The executable fixture also prints calls, checks, hits
and overhead. These are illustrative prices, with no wall-time inference.

| Policy | Clean | Middle veto | Two misses |
|---|---:|---:|---:|
| Pair recount | 48 / 577 | 64 / 769 | 48 / 577 |
| Compact recount | 24 / 391 | 40 / 589 | 24 / 391 |
| Fixed rolling | 10 / 217 | 26 / 415 | 40 / 549 |
| Adaptive rolling | 11 / 225 | 28 / 425 | 41 / 557 |

`break_even` requires the extra overhead to be strictly below saved word
charges on identical windows. Compact, fixed rolling and adaptive cost
137, 147, 155 at one clean window and 264, 182, 190 at two. One reuse
repays probing here. Delayed validation **loses 8** to fixed rolling
clean and **10** after veto. With two misses adaptive loses **166** to
compact. No optimality, model evaluation or measured net gain.

**Handoff.** Runtime can compare these three traces in isolated QEMU,
counting overlap checks, staging, retry and publication, and record image
and peak RAM against a compact loop without unused cache fields. Product
can check per-window counts and failure receipts separately. Keep the
loss against the best fixed comparator in reporting. Revisit selection
after measuring the cost of changing continuity.
