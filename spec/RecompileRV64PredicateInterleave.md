# Interleaved COUNT_LT 7 and terminal recovery

2026-12-16 · Does stopping at the first failed retry change the peer's
visible prefix while preserving the last completed scores? With both
queues ready, A first and one grant per window, predict three A counts
when B fails on its third window. The [serialized control](RecompileRV64PredicateScores.md)
predicts four. Expect identical score retention and a loss to fixed rolling.

## Evidence checked 2026-12-16

- [FreeRTOS Reference Manual v10.0.0 §2.57, p.159](https://www.freertos.org/media/2018/FreeRTOS_Reference_Manual_V10.0.0.pdf#page=159)
  selects another ready equal-priority task on an explicit yield and
  resumes the caller when alone. Adopt a handoff after each successful
  window and drain the remaining FIFO without an idle grant.
- [Zephyr cooperative time slicing](https://docs.zephyrproject.org/latest/kernel/services/scheduling/index.html#cooperative-time-slicing)
  puts the caller behind eligible peers. The same page distinguishes
  rescheduling from a guaranteed handoff. Fix readiness and the next
  preference explicitly. No elapsed-time bound follows.
- [Tokio runtime scheduling](https://docs.rs/tokio/latest/tokio/runtime/index.html)
  permits five runs of A before ready B even when A yields. Eventual
  fairness under bounded tasks and polls cannot justify a two-grant
  bound. Reject an unspecified yield or serialized logs as the oracle.

## Contract and proof

Call `Recompile.RV64.Predicate.CountReplay.Learning.Interleave.replayPair`
from `cold`, then thread only the returned score pair. The two
[score preflights](RecompileRV64PredicateScores.md) run before service.
The previous token scan rejected the function name in those unfinished
files. Renaming it to `preparePair` preserved all preconditions and tests.
Only the pinned compact predicate comes from the proposer. The caller
owns start sequences, budgets, faults and both immutable FIFOs.

- `fair_plan` checks the full order against existing FAIR `pick` and
  `plan .one` on remaining depths. `wait_bound` proves the actual order
  is a prefix. At every offset with two remaining grants, each ready
  job occurs within those two, so at most one peer publication intervenes.
  Global refusal can end service earlier. A private retry consumes no
  second grant.
- `trace_exact` compares the chronological marks to the signed oracle
  through the first refusal. `terminal_pair` keeps both slots and adds
  just the private failed event regardless of suffix. `projection`
  identifies each run with the [recovery executor](RecompileRV64CountRecovery.md)
  on its reached trials, including every report. `job_prefix` proves
  safe slots, signed typed prefixes, full lengths on completion and
  each submitted budget. This uses the existing RV64 block proof chain.
- `aggregate` bounds 32 grants, 512 calls, 1,024 body instructions and
  32 selector checks. `denial` gives no log and unchanged scores.
  `publication` and `last_completed` recover the last completed pair for
  any finite request history, even though serialized logs can disagree.

## Reproduction and observed results

Lean 4.36.0 targeted checks passed. The supervisor owns the full gate.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64PredicateInterleave
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64PredicateInterleave.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64PredicateInterleave.lean
lake env lean -DwarningAsError=true tests/RecompileRV64PredicateInterleave.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateInterleave.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateScores.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateCountReplay.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Use the serialized fixture's signed samples and prices. Training at
A 0,1,3 and B 0,2,…,30 alternated three times then drained 13 B windows.
It retained (1,15). On starts 0,2,4,6 for both queues, observe 5 then 0
in place of 4 at start 4. Stop A gave [4,3] twice. Stop B gave A
[4,3,4] and B [4,3]. Each failed once on retry, preserved the start-2
slot of the failing job and kept (1,15). Clean replay published
[4,3,4,4] twice and (3,3). A mismatch and B veto then recovered at the
same ordinal with a single publication each. All 32 terminal positions
on two full queues matched independent signed prefixes. Malformed and
wrong bindings, live a1, fuel one, stale policy, short credit, overlong,
empty and repeated starts were denied.

Illustrative units / modeled body instructions. R and C mean rolling
and compact for A then B. Charge both setups, both full preflights,
dispatch 5 per reached grant, 4 per job change from A, all discarded
work, retries, checks, reuse and installs per the linked tariffs.
Learning adds 6 per admitted replay and 2 per completed score pair.

| Request | Learned | RR | RC | CR | CC |
| --- | ---: | ---: | ---: | ---: | ---: |
| Train | 1742 / 49 | 1734 / 49 | 2834 / 139 | 1890 / 62 | 2990 / 152 |
| Stop A | 903 / 44 | 833 / 38 | 897 / 44 | 971 / 50 | 1035 / 56 |
| Stop B | 1057 / 52 | 913 / 40 | 1051 / 52 | 1051 / 52 | 1189 / 64 |
| Clean | 1100 / 46 | 880 / 28 | 1092 / 46 | 1092 / 46 | 1304 / 64 |
| Retry and veto | 1288 / 60 | 1280 / 60 | 1492 / 78 | 1492 / 78 | 1704 / 96 |
| Total | 6090 / 251 | 5640 / 215 | 7366 / 359 | 6496 / 288 | 8222 / 432 |

`break_even` cancels common costs on identical scheduled effects. Scan
savings must exceed learning and extra acquisition. RR won by 450 units
against learning. No cold repetition repays this loss. The serialized
5744 versus 5358 comparison has different effects and charges.

**Boundary and handoff.** Assume immutable checked input, reliable
comparison, only private numeric faults and atomic logical publication.
Two 263-bit logical slots, eight retained score bits and 12 block bytes
exclude caller storage, temporary work, lists and audit. No guest RAM,
image, instruction, latency, energy, model or token measurement. No
crash, concurrency, compiler or OS security guarantee. Runtime's
`run_queues` uses staged releases at 5, 12 and 28 publications and can
grant multiple windows. Next compare its actual releases, stores and
terminal prefixes against a release-aware oracle. Product can distinguish
denial from terminal failure and display both prefixes. Report the loss
without inferring guest speed or tuning the selector on this fixture.
