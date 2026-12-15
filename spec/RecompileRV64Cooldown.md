# Per-job rolling bypass on FAIR 2 · 2026-12-15

Can two misses predict enough wasted probes to repay two compact
recounts? Predict a lower modeled cost than all four fixed assignments
on a continuous A and a B with eight consecutive disruptions. Expect a
loss when continuity returns immediately after the second miss.

## Primary evidence checked 2026-12-15

* [CPython 3.13.0 backoff, lines 14–97](https://raw.githubusercontent.com/python/cpython/v3.13.0/Include/internal/pycore_backoff.h)
  increments a bounded exponent on restart and sets the countdown to
  2^k−1, saturating at 4095. Adopt bounded state per site. Reject that
  growth schedule because a delay can outlast this 16-window queue.
* [PostgreSQL 18.0 Memoize, lines 27–50 and 73–79](https://raw.githubusercontent.com/postgres/postgres/REL_18_0/src/backend/executor/nodeMemoize.c)
  distinguishes complete entries and discards a partially filled entry
  under memory pressure. Bypass ends on rescan. Keep retry possible and
  install only complete snapshots. Our trigger is lost continuity and
  compact service still produces a complete successor.
* [PostgreSQL Memoize fix, 2026-11-12](https://www.postgresql.org/message-id/E1xRIwK-00000000NKl-0s4H%40gemulon.postgresql.org)
  reports that eviction could move an entry before its completion flag
  was set. Avoid a shared mutable entry and test colliding stream IDs.
  These sources establish neither an RV64 tariff nor suitable thresholds.

## Interface and proof boundary

Start `Recompile.RV64.Adaptive.Schedule.Resume.Fair.selectTick` with
`.feedback`, empty `Tracker` and one immutable admitted `Table`. Retain
`next` exactly once. Only a funded poll can publish. Each job starts
rolling. Count consecutive populated rolling attempts that could not
slide, including ineligible keys. Reset on hit, cold fill or vetoed
probe. At two misses run compact on the next two services of that job,
then retry rolling. A recovered compact service consumes one turn.
Pause preserves both jobs. Suspension clears only the named slot and
its feedback. A shared streak would penalize the continuous peer.
Permanent bypass would miss a later return to continuity.

* `cooldown_bound` and `cooldown_retry` cover four states and the retry
  sequence. `select_service`, `select_pause` and `select_suspend` show
  which state changes. `select_veto` gives one publication, a discarded
  trial and eight original retry blocks, with only the retry installed.
* `select_refines_global` composes [mixed](RecompileRV64Mixed.md)
  steps across arbitrary finite commands. Each installed slot corresponds
  to that job's last serviced table entry. The FIFO audit checks one
  exact signed count per service, up to 16 reports, 32 block words and
  one validation (zero without credit). The proof uses `mixed_installed`
  through `step_sound` and `RV64.recompile_sound`. Fresh sign-extended
  i32 in a0, x < 7, little-endian pair with fuel two. Only the exact
  single at one with dead a1 and a checked certificate can replace it.
  Invalid source or budget fails admission. No added traps or effects
  are modeled beyond this restricted block contract.
* `select_budget` bounds publication and probe counts by 32.
  `select_wait` and `select_wait_two` give a tight two-peer-publication
  bound for an unserved ready head. Wall time and individual completion
  age are separate. Progress needs funded polls.

Trust truthful liveness and credit, private state, immutable inputs,
serialized calls, atomic installation and unobservable intermediate
work. Exclude arbitrary imported seeds, concurrency, crashes, visible
trial effects and post-commit retry. Two 2-bit states add four bits
(one standalone packed byte, two bytes with one per job). The existing
two 263-bit slots and these states fit in 67 bytes if packed together,
up from 66. Pair and single bodies total 12 bytes. This excludes input,
queue metadata, private draft, recovery, stack and replay history.
No packing, scheduler binary, boot or peak RAM proof. Image size,
retired instructions, latency, energy, area and lifetime costs unknown.

## Bounded replay

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Cooldown
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Cooldown.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Cooldown.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Cooldown.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Cooldown.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Release 16 A then 16 B, both stream zero, stride one. Pause after 12
publications with B entering cooldown. Flip sample zero across the
threshold on each indicated ordinal. This sample leaves at the next
step. Test with and without veto on the last funded poll (B15).
Lean 4.36.0 checked all 1,600 publications against direct signed
arithmetic and encoded AxiomVM (three slots and six fuel per sample).
Tests also cover i32 extrema, malformed bytes, live scratch, wrong
threshold and fuel, denied validation after recovery, pause, suspension
and veto during a miss or bypass.

Use the unchanged [mixed tariff](RecompileRV64Mixed.md) including
dispatch, checking, reuse, installation, shifts and recovery. Charge
10 per rolling reservation including cold starts. Fixed assignments
are static per job. Feedback adds 2 modeled units per initialization,
poll read, service update and explicit reset. Every full trace has 16
dispatches and 15 switches. C means compact and R rolling in A,B order.
Cells give modeled totals without veto. **Add 192 to every cell** for
the final veto, including the discarded work and retry.

| Changed ordinals | CC | RR | RC | CR | Feedback | Feedback minus best fixed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| B4–11 | 4321 | 2915 | 2951 | 4285 | 2757 | −158 |
| None | 4321 | 1581 | 2951 | 2951 | 1713 | +132 |
| B4–5 | 4321 | 1919 | 2951 | 3289 | 2235 | +316 |
| B1–15 | 4321 | 4071 | 2951 | 5441 | 3709 | +758 |
| Both 1–15 | 4321 | 6561 | 5441 | 5441 | 5705 | +1384 |

For B4–11, feedback bypasses B6–7 and B10–11. Against RR it reserves
28 vs 32 probes, keeps 22 slides and 102 calls, checks 4 vs 3 times,
reuses 66 vs 35 times and executes 134 vs 166 body words before veto.
It leads all fixed policies at prefixes 15–18 and 28–32 only.
`select_break_even` proves the strict test against all four for any
common cold input. In this fixture the unpriced margin is 290 units.
The 66 operations cost 132. Unit price 4 still wins and 5 loses.
For additional one-time cost D in these same units, identical cold
replays require floor(D/158)+1 to win. D is unknown.

Across the ten equally weighted cold replays feedback costs 33198
against 35054 for the best single fixed deployment (RR). Choosing
the best fixed assignment separately in hindsight costs 28334.
Only two traces beat their own best fixed policy. Keep the fixed
options. This is a bounded price comparison with no speed, optimality
or release claim. No model run.

**Handoff.** Runtime can replay these ordinals in isolated QEMU, check
the B6–7 and B10–11 decisions and measure instructions, image and peak
RAM against CC, RR, RC and CR. Product can show the private retry and
both crossovers. Public comparisons should include the brief-disruption
loss and distinguish a single deployment from per-trace hindsight.
Next check whether lifecycle changes invalidate both continuity and
cooldown without erasing pending wait.
