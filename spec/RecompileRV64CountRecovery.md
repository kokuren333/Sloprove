# Numeric rolling counts after a failed retry · 2026-12-16

**Question.** Can a mixed-stride COUNT_LT 7 stream retain exactly its
committed prefix and selector when the private count and its one retry
both disagree with signed intent? Predict two publications, one retry and
no suffix work on the third-window double fault, even across a cache clear.
Predict immediate fixed rolling beats delayed validation on this short
continuous input.

## Sources checked 2026-12-15–16

- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  allows a null inverse transition to trigger recomputation for the current
  frame. The floating-point counterexample shows why an approximate inverse
  is insufficient. Drop all prior contributions on recovery and rescan
  eight signed integers. A rescan can itself fail the independent check.
- [SQLite §5](https://www.sqlite.org/windowfunctions.html#udfwinfunc)
  removes 4, inserts 8 and reads 16 without destroying the aggregate
  context. Separate the read from publication. [SQLite testing §3.4](https://www.sqlite.org/testing.html)
  injects I/O or memory failure during crash recovery. Apply that test
  pattern to the second private count and inspect the previous state.
  Neither database supplies our single-retry or volatile atomicity contract.
- [DuckDB, 2025-02-14](https://duckdb.org/2025/02/14/window-flying)
  batches leaves and intermediate tree states up to 2048 rows. That is
  a competing strategy for larger workloads. Here the original eight
  pairs need no tree or retained aggregate to independently recover,
  and the next request must remain untouched on refusal.

## Executable contract

Use `Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery.replay` on up
to 16 commands from empty state. `submit` requires a [FAIR entry](RecompileRV64Fair.md)
via `acceptWindow`. Reject invalid original bytes, source fuel or oversize
offers before submission. Live a1 or a wrong bounded offer prevents
compact execution. Use the [mixed](RecompileRV64Mixed.md) eligibility,
stride 1–3, raw overlap and validation-credit rules. Each fresh RV64 call
uses sign-extended i32 in a0, original little-endian pair at fuel two,
or the certified single at one with dead a1. No extra source fuel per call.
Pre-reserve a whole retry and both checks before starting a window.
Suspension clears the slot including the selector, with no publication.

Compute the expectation once directly from all eight signed inputs.
The fixture can substitute any UInt8 for either private count. These are
test inputs only. A mismatch or caller veto discards the first draft.
Use `stage .pair none` once, check again and install only a matching
candidate. Refusal ends this invocation. A new replay starts empty.
No guest model, generated instructions or imported cache.

- `draft_exact` projects the successful nonveto branch of `mixed_installed`
  back to `mixedDraft`. Changing the late veto leaves that draft identical.
  Existing `step_sound` uses `RV64.recompile_sound`. `attempt_exact`
  identifies the readings, retry decision, installed bits, count and
  selector even when a substitution equals the correct count.
- `resources` uses the existing veto trace as an upper bound. The suffix
  after the draft is empty or exactly eight original pairs. At most
  16 block calls, 32 body instructions and one fresh recompile check
  per submitted window, zero checks of that kind without credit.
  `run_bounds` bounds the 16-command batch by 256 calls and 512 body
  instructions. Count comparisons and caller code are separate.
- `run_exact` gives the same ordered clears, publications, retry flags
  and refusal for every mode and preserves the cache invariant.
  `committed_prefix` equates the actual numeric output to signed recounts
  up to the first failed retry. `refusal` and `rollback` retain the preceding
  slot, adding only the failed audit row. `terminal` proves equality of the
  entire run under any appended commands, hence identical cost.

Trust immutable admitted data, truthful liveness and funding, a reliable
signed checker, intact metadata and bits, private execution and one
serialized atomic install/publication. Faults affect counts only.
Excludes concurrent effects, corrupted checker or inputs, crash recovery,
new traps, hardware fault detection and post-commit rollback. One logical
slot is [263 packed bits including presence](RecompileRV64Mixed.md).
The two blocks occupy 12 bytes. Allow additional input, private draft,
retry, checker and caller storage. Lists and reports are offline evidence.
Image size, peak RAM, latency, energy, area and actual guest instructions
are unknown. This single stream does not prove FAIR scheduling on refusal.

## Reproduction and observations

Lean 4.36.0 targeted checks passed.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64CountRecovery
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64CountRecovery.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64CountRecovery.lean
lake env lean -DwarningAsError=true tests/RecompileRV64CountRecovery.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64CountRecovery.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Use [6,6,7,7,7,7,7,7,6,7,-1,7] at starts 0,2,4. Replace the third
private 2 by 3, then optionally the retry's 2 by 0. Repeat with suspension
immediately before the third request. All 24 runs agreed with signed
arithmetic and encoded AxiomVM (stack three, fuel six per input).
Clean and recovered outputs were [2,1,2] with zero and one retries.
Double failure gave [2,1] and one retry, preserving the start-2 slot or
the empty reset state. Appending [6,6] provides start 6 with count 4.
It ran after success. After refusal even an intervening clear changed
nothing. Guards include malformed source and offer, live scratch, wrong
threshold, fuel one, veto with failed retry, 0 and 8, extremes and a
matching substitution.

Charge setup 4 once, command dispatch 5 including admission, installation
or clear 4, refusal 3, signed oracle 16 per window, 3 per pass, 2 per
comparison and 5 per recovery. Add 10 per rolling probe, 3 per shifted
sample, 10 per body instruction, 2 per call, 1 per fold, 8 per validation
and 2 per selector reuse. Count all discarded calls. Cells show modeled
body instructions / illustrative total units for identical inputs and
faults within each row. No measurements of elapsed time.

| Third window | Pair | Fixed compact | Fixed rolling | Adaptive |
| --- | ---: | ---: | ---: | ---: |
| Clean | 48 / 646 | 24 / 460 | 12 / 322 | 13 / 330 |
| Recover | 64 / 840 | 40 / 654 | 28 / 516 | 29 / 524 |
| Refuse | 64 / 839 | 40 / 653 | 28 / 515 | 29 / 523 |
| Clear, clean | 48 / 655 | 24 / 475 | 18 / 421 | 20 / 437 |
| Clear, recover | 64 / 849 | 40 / 669 | 34 / 615 | 36 / 631 |
| Clear, refuse | 64 / 848 | 40 / 668 | 34 / 614 | 36 / 630 |

`break_even` cancels the identical observation charges against both
fixed competitors. Delayed validation loses 8 units per cold replay,
16 with a reset. No positive number of identical cold repetitions
repays that deficit. Refusal costs one less than recovery because it
charges 3 instead of 4 for the final action. Never compare those rows
as interchangeable services. No optimality claim or model trial.

**Handoff.** Runtime can compare both private readings, reached retry
blocks, preserved slot and publication log with the reset and suffix
controls on the isolated guest. Product should expose terminal refusal
alongside the committed prefix. Report the fixed rolling win and keep
guest effects separate from dispatch traces. Switch to checking the
caller boundary before tuning this selector again.
