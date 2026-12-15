# Atomic four-of-eight alarm publication

2026-12-15 · Can the [probe](RecompileRV64Probe.md) retry once without
duplicating an alarm or advancing the selector on terminal failure?
Predict that flipping batch three and its retry leaves exactly the first
two alarms and selector 2. Removing the second flip should give three
publications and selector 1. Fixed full should win both histories.

## Evidence checked 2026-12-15

- [SQLite testing §§3.3–3.4](https://www.sqlite.org/testing.html)
  checks for completion or complete rollback under simulated damage
  and also fails recovery itself. Adopt the compound case and compare the
  whole committed prefix. A final alarm alone misses duplicates.
- [Linux 6.12 fault injection, proc entries and error injectable functions](https://docs.kernel.org/6.12/fault-injection/fault-injection.html)
  distinguishes an injected Nth failure from a pending one and requires
  state changes to be absent or recovered at the error boundary. Count
  only reached flips. Test a pending second flip after a clean first pass.
- [AWS Durable Execution SDK, idempotency and retries](https://docs.aws.amazon.com/durable-execution/patterns/best-practices/idempotency/)
  scopes its at-most-once guarantee to an attempt. Retrying an operation
  can still repeat its effect. Keep both computations private and publish
  once. Reject retrying publication or looping until success. None of
  these systems establishes volatile RV64 caller behavior.

## Contract and proof

Use `Recompile.RV64.Predicate.Monitor.Probe.Recovery.attempt` with
`.probe` and counter zero initially. The caller owns immutable requests,
policy and offline flip flags. Keep the [monitor](RecompileRV64Monitor.md)
admission check including the skipped suffix, visited vetoes and signed
i32 inputs. A denied batch ends this stream without any retry. The
independent check counts all eight inputs below 7 directly. On mismatch
use all eight original little-endian pairs at fuel 2 on fresh calls,
then compare against the same intent. Only a checked Boolean reaches the
caller. Keep diagnostics private. A recovered publication decrements a
positive counter and leaves zero at zero. A failed probe supplies no
evidence for arming. Both refusals leave the counter unchanged.

Lean proves the following for every finite serialized input in this model.

- `pairs_exact` applies the existing signed schedule count to original
  executions. `published_binding` uses `Probe.binding` through
  `accepted_recompile` and `RV64.recompile_sound` for the exact compact
  source, original, dead a1 and single at fuel 1, even on recovery.
- `attempt_exact`, `faults_exact`, `replay_exact` and `terminal` relate
  the stopped log to signed intent and the reached flips. Appending a
  refusal after any successful prefix adds just that terminal entry with
  equal incoming and outgoing selectors, regardless of the suffix.
- `retry_bound` and `body_bound` allow one retry per admitted attempt,
  at most 16 calls and 32 body words including the retry. The caller
  reserves the second pass up front. No cross-call fuel borrowing.
- `cumulative` charges each reached recovery, even on failure.
  `recovery_break_even` cancels common checks, retries and outputs only
  because all three modes have identical stopped outcomes. The chosen
  scans plus selector fees must still beat both fixed scan totals.

## Bounded replay

Keep the earlier scan prices, including setup, admission, dispatch, guards
and vetoes. Charge publication 2 only on success. Add 16 per admitted
signed count, 2 per comparison, 3 per refusal and 5 for recovery setup.
A retry adds 5 + 8 × (2 + 2 × 10) + 2 = 183. Probe adds 1 per attempted
batch and 2 per actual mode change. Denial costs 20 for probe and 19 for
each fixed policy. Static bodies occupy 12 bytes together. Prices are
illustrative assumptions in one unit.

A = [6,6,6,6,7,7,7,7], B = [7,7,7,7,6,6,6,6]. Start at zero.

| Input and flips | True publications | Consumed flips | Retries | Probe | Early | Full |
|---|---:|---:|---:|---:|---:|---:|
| B × 3, third | 3 | 1 | 1 | 600 | 627 | 579 |
| B × 3, third and retry | 2 | 2 | 1 | 601 | 628 | 580 |
| B, retry only | 1 | 0 | 0 | 151 | 148 | 132 |
| A, fourth call vetoed, first pass flipped | 1 | 1 | 1 | 293 | 292 | 330 |
| A × 8 then B × 8 | 16 | 0 | 0 | 1864 | 1936 | 2112 |
| (A B) × 8 | 16 | 0 | 0 | 2168 | 1936 | 2112 |

Both selector predictions held. Probe lost 21 to full on both three-batch
runs. Grouped saved 72 and alternating lost 232 against early. No search
beyond these three policies. A mixed signed prefix gave false then true,
with selectors 3, 2, 2 through refusal. The false batch needed its last
sample to establish five misses. Additional suffix work after refusal
changed neither log nor charge. All 84 denial controls passed across
four counters and three modes, including malformed tail, live scratch,
fuel 1, wrong threshold, truncated offer, wrong source and excess length.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Recovery
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Recovery.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Recovery.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Recovery.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Recovery.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Probe.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

## Handoff and limits

Runtime should stage the bit and selector together and replay both B
cases on the isolated guest. Observe actual publications, reached faults,
selector and refusal before accepting more work. Product should expose
the committed Boolean prefix plus refusal separately from exact counts.
Report the fixed-full loss alongside the grouped result. The log and
cost replay are offline only. Only a four-state counter crosses successful
boundaries. Assume reliable admission, comparison, private storage,
scratch liveness and the [block contract](RecompileRV64.md). Flips model
private Boolean corruption only. Detection reliability, traps outside
the blocks, concurrent observers, crash persistence, guest isolation and
post-publication faults remain outside the proof. No model or QEMU run.
Actual caller instructions, image, peak RAM, latency, energy, area and
lifetime payback are unknown.
