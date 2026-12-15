# Publishing learned rolling scores after both jobs finish

2026-12-16 · Can COUNT_LT 7 keep earlier publications on a double failure
while retaining only the last completed score pair? Predict that training
to (1,15) and failing the third window in either job keeps (1,15), even
after all of job A succeeds. Expect (3,3) after clean completion and a
loss to fixed rolling when the learned preference for B becomes stale.

## Design checks on 2026-12-16

- [Zephyr Settings handlers](https://docs.zephyrproject.org/latest/services/storage/settings/index.html#handlers)
  defer applying interdependent settings until the full load has finished.
  Use the distinction between individual loads and `h_commit` for the
  private candidate and the final score decision. Reject updating a score
  at the last window of its own job because the peer can still fail.
- [Linux 6.11 BPF hash maps](https://docs.kernel.org/6.11/bpf/map_hash.html)
  specify atomic replacement of an existing element by `bpf_map_update_elem`.
  Keep the pair in one logical value. This supplies no atomic store
  guarantee for two guest bytes.
- [SQLite savepoints §2](https://www.sqlite.org/lang_savepoint.html#savepoints)
  allow an outer rollback to undo an inner release. Reject that rule for
  the public log. A completed window remains observable after a later
  failed retry. Only unpublished scores and private drafts are discarded.

## Interface and boundaries

Call `Recompile.RV64.Predicate.CountReplay.Learning.step` with `cold`
initially and the returned scores thereafter. Only the nine source bytes
come from a proposer. The caller pins revision 1, jobs A and B, budgets,
liveness and private fault injection. Each job uses the existing
[CountReplay preflight and recovery](RecompileRV64PredicateCountReplay.md)
from an empty cache. Both must pass before dispatch. The ordered jobs
are serialized here. A failed A skips B. A failed B leaves A visible.
Only scores cross requests, including denial. Each successful window
installs its own checked cache. The audit exposes the last good slot.

- `rechecked`, `denial` and `job_exact` connect fresh admission to
  the typed signed i32 intent, bound blocks and fuel, signed prefix,
  completion length, safe cache and budgets via `published_exact`,
  `resource_bound` and the existing RV64 recompilation proof chain.
  No choice can skip a malformed suffix or authorize a fallback.
- `score_exact` relates the sum of stride minus one to final start
  minus final ordinal. Require start zero, one stream per job, advances
  1–3 and total excess at most the number of advances. Score only once
  per submitted sequence, even on private retries. Recheck actual sample
  overlap independently. Scores 0–11 choose rolling, 12–15 compact.
- `publication` and `terminal_slot` separate the private failed attempt
  from the unchanged prefix, slot and selector. `last_completed` proves
  the retained pair for any finite sequence equals the last admission
  with no refusal in either signed oracle history, or the initial pair.
  `same_effects` equates counts, retries, refusal and skipped work for
  any two mode pairs. Learned scores are private policy state.
- Each job has 1–16 windows of width eight. Reserve 32 body instructions
  per window. Across two jobs allow 512 calls, 1,024 body instructions
  and 32 selector checks. Two four-bit values suffice logically between
  requests. The candidate, per-job slots (263 packed bits each), blocks
  (12 bytes combined), drafts, lists and audits require additional space.

Compared the adjacent runtime's `run_queues` and plan selection at
`91ba6c2f` by inspection. It retains two bytes, uses the same cutoff
and computes final excess after two interleaved 16-window queues.
Here A runs before B, starts may advance by three, and overlap, validation
and recovery use the Lean mixed executor. This proof does not cover that
C scheduler, emitted caller, guest stores or crash recovery. Assume
immutable caller inputs, truthful metadata, bounded allocation before
Lean construction, reliable checking and serialized atomic publication.
Only private counts can be disturbed. No new authority, transport or
guest code. No model, token, QEMU or time measurements in this increment.

## Reproduction and results

Lean 4.36.0 targeted checks passed.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64PredicateScores
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64PredicateScores.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64PredicateScores.lean
lake env lean -DwarningAsError=true tests/RecompileRV64PredicateScores.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateScores.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateCountReplay.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Use the prior 14 samples, padded with zeros for training. Train A at
0,1,3 and B at 0,2,…,30. Both matched direct signed counts. Then use
starts 0,2,4,6 for both jobs. Read 5 then 0 instead of 4 on window three.
The affected job returned [4,3] with the start-2 cache and an eight-pair
retry. Both failures retained (1,15). Clean replay published [4,3,4,4]
twice and one pair (3,3). A subsequent mismatch on A and veto on B
each recovered once. Both jobs completed and republished (3,3).
Denials retained both scores with no audit, including a bad fourth frame
in B after a scheduled A fault, live scratch, fuel one, incorrect offer,
wrong intent, trailing byte, stale revision, short budget, 0 or 17 frames,
stream change, backward, repeated, excessive or unsupported starts.

Each cell gives illustrative units / RV64 body instructions. R means
fixed rolling, C fixed compact, in A then B order. Use the existing
[recovery prices](RecompileRV64CountRecovery.md) with dispatch 5,
source check 12 per job, preflight 3 and stride check 1 per submitted
frame even on an undispatched suffix. Learning adds 2 for selection,
4 for staging both scores and 2 for publication only on completion.
Setup and execution charges apply to reached jobs. Denial cost is unknown.

| Request | Learned | RR | RC | CR | CC |
| --- | ---: | ---: | ---: | ---: | ---: |
| Train | 1722 / 49 | 1714 / 49 | 2814 / 139 | 1870 / 62 | 2970 / 152 |
| Stop A | 577 / 28 | 571 / 28 | 571 / 28 | 709 / 40 | 709 / 40 |
| Stop B | 1113 / 54 | 969 / 42 | 1107 / 54 | 1181 / 60 | 1319 / 72 |
| Clean | 1072 / 46 | 852 / 28 | 1064 / 46 | 1064 / 46 | 1276 / 64 |
| Retry and veto | 1260 / 60 | 1252 / 60 | 1464 / 78 | 1464 / 78 | 1676 / 96 |

`break_even` cancels identical preflight, setup and mark charges. Scan
savings must strictly exceed learning and any extra acquisition cost.
Learned lost 5744 to 5358 for RR over the five admitted requests.
No positive setup cost pays back on cold repetitions. No optimality
claim. The earlier single-job adaptive loss of 430 versus 422 reproduced
under its own prices.

**Handoff.** Product can distinguish denial, a stopped prefix and a
completed pair update. Report the loss and the serialization limit.
Runtime should next compare interleaved release and refusal traces with
the signed oracle, including prior scores, slots, actual stores, retired
instructions, image and peak RAM. Revisit selection only with measured
evidence for a workload where fixed rolling loses.
