# Live FAIR 2 with per-job rolling selection · 2026-12-15

Can a scheduling change invalidate optimization history during a grant
without losing work or extending a ready peer's wait? Test whether the
158-unit advantage on B4–11 survives four changes. **It does not.** Both
jobs keep their FIFO positions and wait guarantees, but the first reset
cancels the pending bypass. Fixed rolling wins every switched replay.

## Evidence checked 2026-12-15

- [Zephyr Settings, Handlers](https://docs.zephyrproject.org/latest/services/storage/settings/index.html#handlers)
  separates individual loads in `h_set` from `h_commit` after full loading.
  Stage the pinned identifier and activate explicitly. Clearing on every
  write would erase useful evidence even on re-adding the active setting.
- [Linux 6.12 livepatch §§3–3.1](https://docs.kernel.org/6.12/livepatch/livepatch.html)
  allows cancellation during transition and describes designated loop
  locations with consistent state and no locks held. Use a completed
  publication as the switch boundary. The [cumulative patch limitation](https://docs.kernel.org/6.12/livepatch/cumulative-patches.html)
  rules out assuming simple atomic restoration after replacement.
  Revert here selects the builtin for future grants. It cannot undo I/O.
- [PostgreSQL 18.6 release notes](https://www.postgresql.org/docs/18/release-18-6.html)
  report cached plans surviving changes to role attributes or ownership
  that affected their assumptions. Key invalidation to effective settings.
  Here both jobs share one scheduling policy. Clearing both is a conservative
  contract choice. A quantum change alone does not alter signed arithmetic.
  None of these sources proves the RV64 protocol or its prices.

## Interface and proof scope

Use `Recompile.RV64.Adaptive.Schedule.Resume.Fair.sessionTick` from an empty
`Session` with one immutable admitted table, independent pin and strategy.
Install each successor once. The guest chooses among preverified services.
`sessionRun` and `sessionCost` are offline replay and pricing functions.

* `session_add` and `session_enable` require credit, matching intent
  and the supported version 1, limit 2. Enable also requires a slot
  and no veto. Refusal returns to builtin. `session_control` preserves
  releases, cursors and the whole dispatch. Exactly a change between
  builtin four and FAIR 2 clears both slots and both cooldowns.
  `session_pause` preserves everything. Resetting dispatch would lose
  a peer's accrued wait. Unfinished grants use the original remainder.
* `session_service` identifies the selected mode, grant and isolated update.
  `session_cold` proves an empty slot with denied validation or an
  ineligible key cannot slide and runs eight original pairs, sixteen
  with veto. A retained certificate may still be reused with no new check.
  `session_veto` discards the trial, installs the pair retry and publishes
  one recount with one cursor advance.
* `session_refines_global` uses the [selector](RecompileRV64Cooldown.md)
  for each mixed service and the [scheduler](RecompileRV64Lifecycle.md)
  for dispatch alignment. Across arbitrary finite commands the audit
  reconstructs FIFO ordinals, signed counts and waits. Each installed
  cache belongs to its job's last serviced entry. The proof follows
  `select_refines_global` through `mixed_installed`, `step_sound` and
  `RV64.recompile_sound`. Fresh sign-extended i32 in a0, x < 7, exact
  little-endian pair at fuel two. Only dead a1 and the exact certified
  single at one allow substitution. Invalid source, fuel or oversize
  input fails admission. No general trap or timing equivalence.
* `session_wait` and `session_wait_two` give a tight two-publication bound
  for an unserved ready head including earlier debt. Progress needs
  funded polls. `session_budget` bounds publications and probes by 32.
  At most 16 reports, 32 body words and one funded check per window,
  zero checks without credit. `session_ledger` bounds control events
  plus publications by command count, resets by control events and
  builtin grants by dispatches.

Trust serialized calls, truthful liveness and credit, private drafts,
atomic installation, and a caller bounding ingress and reserving a whole
poll including retry. Exclude imported state, concurrency, crashes,
executable patching and rollback after publication. Two 263-bit caches,
two 2-bit cooldowns and a 2-bit phase would pack into 67 bytes. Pair
and single bodies occupy 12 bytes. These exclude queue metadata, table,
draft, retry, stack, scheduler and offline history. No packing or boot
proof. Image, peak RAM, retired instructions, latency, energy, area and
lifetime costs remain unknown. No model runs.

## Reproduction and results

Lean 4.36.0 passed the targeted checks below.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Session
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Session.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Session.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Session.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Session.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

Release 16 A then 16 B from the [cooldown fixture](RecompileRV64Cooldown.md).
Flip sample zero on B4–11, B4–5 or neither. Pause after publication 12
and stage FAIR 2. Both cursors are six and B is in `skipTwo` on both
disrupted feedback traces. The staged control finishes without activation.
The switched trace enables and re-adds after 12, disables after 15 with
one grant unit and one peer wait left, enables after 18, reverts after
23, stages and denies enable credit after 26, stages and vetoes activation
after 28. Repeat with a final private veto on B15. All 60 runs and 1,920
publications matched direct signed arithmetic and encoded AxiomVM with
three slots and six fuel per sample. Checks cover both caches, cooldowns,
ordinals, tags and waits, wrong pin, stale or denied activation, malformed
source and offers, live a1, wrong threshold, low fuel and denied checks.

Use [mixed prices](RecompileRV64Mixed.md) for body words, dispatch,
validation, reuse, shifts, recovery and installs. All five strategies
process identical controls within each row. Charge one per input and per
poll selection, lifecycle event prices, three per grant plus two for FAIR
depth, four per switch and four per slot cleared. Feedback pays two per
initialization, poll read, update and cooldown clear. Staged has 16 builtin
grants. Switched has 11 builtin and five FAIR grants, ten management inputs,
60 event units and eight slot clears. Both have 15 job changes.

Cells give **modeled units / RV64 body words**, with compact C and
rolling R in A,B order. Final veto adds **192 / 16** to every cell.

| Controls | B changes | CC | RR | RC | CR | Feedback | Feedback minus best fixed |
|---|---|---:|---:|---:|---:|---:|---:|
| Staged | 4–11 | 4328 / 256 | 2922 / 166 | 2958 / 151 | 4292 / 271 | 2764 / 134 | −158 |
| Staged | 4–5 | 4328 / 256 | 1926 / 76 | 2958 / 151 | 3296 / 181 | 2242 / 90 | +316 |
| Staged | None | 4328 / 256 | 1588 / 46 | 2958 / 151 | 2958 / 151 | 1720 / 46 | +132 |
| Switched | 4–11 | 4481 / 256 | 3221 / 162 | 3519 / 179 | 4183 / 239 | 3369 / 162 | +148 |
| Switched | 4–5 | 4481 / 256 | 2889 / 132 | 3519 / 179 | 3851 / 209 | 3037 / 132 | +148 |
| Switched | None | 4481 / 256 | 2557 / 102 | 3519 / 179 | 3519 / 179 | 2705 / 102 | +148 |

On switched B4–11, RR and feedback both reserve 32 probes with 18 slides,
130 calls, ten checks and 88 reuses before veto. Resets prevent every
bypass. `session_break_even` proves that feedback must price its operations
below the unpriced margin over the best of the four fixed assignments.
Here 74 operations cost 148 against zero margin. Repetition cannot repay
the loss. Staged B4–11 has 290 units of margin and 66 operations. With
additional one-time cost D in the same units, winning requires
floor(D/158)+1 identical cold replays. D is unknown. These are tested
costs for certified services. No cost optimum or speed claim.

**Handoff.** Runtime can check the explicit yield at 12 and preserved
grant at 15 in isolated QEMU. Measure retired instructions, linked image
and peak RAM against all four fixed choices. Product can show the canceled
bypass and single recovery. Report the loss alongside the staged win.
Next distinguish a job-local service change from a global scheduling
change and check whether an unaffected peer keeps its valid state.
