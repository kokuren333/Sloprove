# Bounded selection across four-of-eight alarms

2026-12-15 · Can the last published scan tell us when to stop paying
early-exit guards? Predict that grouped A then B saves 96 units over
fixed early before selector costs. Alternating A and B should lose even
with free selection. Keep the [monitor contract](RecompileRV64Monitor.md)
and tariff fixed throughout.

## Primary evidence checked 2026-12-15

- [PostgreSQL 18 PREPARE, Notes](https://www.postgresql.org/docs/18/sql-prepare.html)
  compares a generic plan with the average estimated cost of five
  initial custom plans and allows forcing either alternative. Adopt the
  forced controls and decide from past work. Reject averaging across an
  entire run here. A switch in input order can invalidate old estimates.
  Database planning costs give no bound on RV64 execution.
- [Spark 3.5.8, Converting sort-merge join to broadcast join](https://spark.apache.org/docs/3.5.8/sql-performance-tuning.html#converting-sort-merge-join-to-broadcast-join)
  uses runtime size information and warns that converting can cost more
  than starting with broadcast. Charge observation and transitions, even
  at the end. Reject inspecting the current stopping point before choosing
  its policy. That would require doing work that a full scan avoids.
  Distributed join statistics do not justify a probe interval here.

The prior monitor's `fixed_floor` rules out winning by adapting just the
instruction choice at shared prices. Instead compare one prespecified
three-publication interval against both fixed scan policies. No training
or interval search. Seven visits already lose at these prices, 118 versus
114. Deliberately trigger only at eight and test that distinction.

## Offline interface and proof boundary

Start `Recompile.RV64.Predicate.Monitor.Probe.step d batch` with d = 0.
Zero selects early. An eight-visit early publication sets d to 3, any
shorter one leaves zero. Positive d selects full and decrements on
publication. `trigger`, `countdown` and `mandatory` prove this rule. There
is no bound on the number of rejected attempts before the next success.
`refusal` returns no bit and retains d. A rejected batch consumes no
slot. Only d survives across calls. History, tariffs and the two control
executions are offline diagnostics.

`binding` uses `accepted_recompile` through `RV64.recompile_sound` for
the exact versioned source, pair, dead a1 and fuel mapping 2 to 1 for
every input. A fixed single is prevalidated. At each fresh call a visited
veto selects the validated original once before any execution. A skipped
veto has no effects. `veto_pair` and `publication` cover this choice and
the 4–8 visits, at most 16 body words. `step_exact`, `count_exact` and
`history_exact` establish one optional response per attempt against signed
filtering and relate success to the existing exact-count service.
The alarm alone is public. Caller-owned immutable requests, honest vetoes
and scratch liveness, bounded buffers, serialized calls and the
[block assumptions](RecompileRV64.md) still apply. No asynchronous
revocation, persistence, host parser, actual caller, hardware traps,
security isolation or post-publication recovery proof.

## Experiment and result

A = [6,6,6,6,7,7,7,7] and B = [7,7,7,7,6,6,6,6]. All 16 alarms
were true under all three schedules in both runs. Charge the existing
setup, admission, dispatch, guards, body words, recovery and publication.
Reserve setup plus admission on refusal (16 here). Assume an additional
u = 1 per attempt for selecting, observing and retaining the counter and
v = 2 per mode change, including the last transition. These prices are
illustrative. Fixed policies pay neither extra fee.

| Order from zero | Full | Early | Selected before fees | Changes | With fees | Saving vs best fixed |
|---|---:|---:|---:|---:|---:|---:|
| A × 8 then B × 8 | 1824 | 1648 | 1552 | 4 | 1576 | 72 |
| (A B) × 8 | 1824 | 1648 | 1850 | 7 | 1880 | −232 |

For any finite history, `overhead` and `break_even` require attempts × u
plus changes × v to fall strictly below both cumulative signed savings
before fees. Each differing decision contributes the forced cost minus
the selected cost. Losses carry forward. Grouped needs 16u + 4v < 96.
At u = 5, v = 3, 4, 5 gave 1644, 1648 and 1652. Alternation repeatedly
places full scans on A and early probes on B. Even zero fees lose by 202
to early and 26 to full. No general advantage or lifetime payback follows.

Nine malformed inputs at all four counter values refused unchanged,
including wrong intent, a live scratch, wrong fuel and a malformed
skippable tail. Each retry on [7,7,7,7,7,6,6,6] published false.
Terminal veto on B cost 148 from zero and 130 from three. A veto in
A's suffix cost 77 from zero and 132 from one, with four and nine
body words respectively. These are executable checks. The earlier gate
failure flagged the monitor admission function's reserved name. Renamed
it to `acceptBatch` and reran the unchanged monitor fixture and token scan.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Probe
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Probe.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Probe.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Probe.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Probe.lean
python3 scripts/gen_aggregators.py --check
~~~

Runtime should replay both orders and both controls on the isolated
guest, count actual committed alarms and measure end-to-end instructions,
image and reserved and peak RAM. The two fixed bodies occupy 12 bytes
together. Total image, physical counter storage, latency, energy and
deployment costs remain unknown. Product should keep the Boolean service
separate from exact counts. Report the alternating loss alongside any
grouped result. No QEMU, model or deployment run in this experiment.
