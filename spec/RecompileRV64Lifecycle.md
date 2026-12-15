# Changing FAIR 2 with two live RV64 queues · 2026-12-15

Can a staged policy change preserve FIFO publication and the two-publication
wait bound while a grant is unfinished? We predicted that retaining the entire
dispatch would work and clearing its wait would fail. A second prediction, that fewer
waits at two improve the worst B release-to-service age, **failed**.

## Evidence checked 2026-12-15

- [Linux sched_ext, overview and switching](https://docs.kernel.org/scheduler/sched-ext.html)
  describes activation, partial switching and abort to the default class
  on internal errors or stalled runnable tasks. Adopt explicit fallback
  and a separate event. Exclude executable extensions and watchdogs.
  The [December 7 watchdog proposal](https://lore-kernel.gnuweeb.org/sched-ext/sashiko-outbox-254102@kernel.org/T/)
  describes a scan stopping at the first expired task and delaying detection
  in other schedulers. This is a patch report, with no assumption of merge.
  Our two FIFO heads are checked at each returning poll. There is no stall
  detection for a call that never returns.
- [Zephyr scheduling, cooperative and preemptive slicing](https://docs.zephyrproject.org/latest/kernel/services/scheduling/index.html)
  allows immediate resumption without an eligible peer and runtime slice
  changes. Its timer resets on scheduling a new thread and cannot ensure
  equal CPU time. Retain readiness checks. Reject resetting a grant on
  configuration writes, since a write does not service the waiting peer.
  Measure head wait and release age separately.

## Executable contract and proof

Start `Recompile.RV64.Adaptive.Schedule.Resume.Fair.liveTick` with empty
`Live`, immutable admitted [window tables](RecompileRV64Fair.md) and an
independent caller pin. The only policy payload is two UInt8 fields
(version 1, limit 2), with no executable data. The caller supplies commands,
credit and veto, bounds ingress and installs each receipt's successor once.
A funded add checks both fields against intent and the supported identifier.
Enable rechecks intent and the slot. Re-adding an enabled policy retains it.
Disable retains a staged slot. Revert, mismatch, absent credit or activation
veto clears it. All select fixed four for the next fresh grant after
deactivation. A work pause reserves nothing. A poll reserves a complete
window including one private recovery. The policy, window and block
validation budgets are separate.

- `control_preserves_pending` retains the entire system, including both
  caches, release counts, cursors, remaining grant and peer wait.
  `unfinished_grant` gives identical polling under any two policies while
  the current queue can continue. A management receipt has no publication.
- `lifecycle_refines_global` composes singleton `local_refines_global`
  runs across arbitrary finite commands. Each publication has the next
  per-FIFO ordinal and exactly one signed COUNT_LT 7 recount. Final
  cursors agree with the reconstructed history. `lifecycle_wait` bounds
  prior wait plus unserved suffix publications by two for each ready head.
  `lifecycle_wait_two` attains two even across activation and revert.
- `veto_single_publication` discards the draft and charges both attempts
  while advancing one ordinal. The [rolling executor](RecompileRV64Rolling.md)
  uses the RV64 recompile_sound chain with the exact little-endian pair at
  fuel two and a single at one only for dead a1. Unsupported source or
  budget cannot enter the table. Recovery uses the original pair.
- `lifecycle_resources` bounds publications by 32, reports by 16 per
  publication in aggregate and body words by 32 per publication in
  aggregate. The audit also bounds each individually. `lifecycle_validation`
  bounds each window by its zero or one block check credit. Two installed
  rolling caches and one three-state phase survive. Private working storage,
  table, stack and image still need guest accounting. Trace lists and
  cost replay are offline only. Controls can repeat without progress.
  No crash, concurrency, post-publication rollback, elapsed time, binary,
  transport or guest boot guarantee.

## Reproduction and bounded results

Lean 4.36.0 passed the following checks.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Lifecycle
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Lifecycle.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Lifecycle.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Lifecycle.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Lifecycle.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Fair.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

For the short trace, release four A, poll, release B, poll, pause at wait one,
add, enable, disable, revert, then poll three times. Veto A ordinal 2.
The last three publications are A2 = 6 (one slide and eight retry calls),
B0 = 3 and A3 = 5. Clearing the wait instead permits A2 and A3 before B.
A separate two-hot-cache case finishes B's grant, then issues A a grant
of two if enabled or four after disable, revert or activation veto.
Controls cover wrong version, unsupported limit even with matching pin,
stale enable, both credit refusals, low fuel, malformed source and offers,
live a1 and threshold 8.

The full trace uses the [same 32 arrivals](RecompileRV64Fair.md) and optional
A15 veto. Add and enable after five publications, disable after 12,
re-enable after 14 and revert after 28. Across 20 rows, independent release
indices, direct signed arithmetic and encoded AxiomVM (three slots and six
fuel per sample) agreed with FIFO, waits, recovery and counts.

Compare identical work actions and vetoes. Static deployments have no
management interface. Their costs compare application service only.
The staged run pays for the entire control path. Use the FAIR tariff
including both selectors, plus one per management input, one per live
poll selection and [Schedule event prices](RecompileRV64Schedule.md)
(add 6, enable or disable 4, revert 7). FAIR observations cost two per
fresh FAIR grant. Full staged overhead is 84 units, comprising 5 inputs,
25 for events,
32 for selection and 22 for depth.

| Policy | Short clean / veto | Full clean / veto | Full dispatches / changes | Waits at two | Worst A / B age |
|---|---:|---:|---:|---:|---:|
| Fixed 1 | 438 / 636 | 1628 / 1820 | 32 / 23 | 0 | 14 / 15 |
| Fixed 2 | 432 / 630 | 1532 / 1724 | 16 / 11 | 9 | 13 / 15 |
| Fixed 4 | 432 / 630 | 1523 / 1715 | 13 / 11 | 9 | 15 / 13 |
| Always FAIR 2 | 438 / 636 | 1567 / 1759 | 15 / 13 | 7 | 15 / 14 |
| Staged | 462 / 660 | 1621 / 1813 | 15 / 13 | 7 | 15 / 14 |

Age counts all intervening publications since release, including earlier
same-FIFO jobs. The full sum is 172 in every row. Fixed four wins on full-trace
modeled cost, fixed one avoids waits at two. Staged loses 98 units to
fixed four. The veto adds 192 units on the full trace and 198 on the
short trace, where the next A window validates again. No identical cold
repetition breaks even. `lifecycle_no_gain` proves the conditional
inequality for equal volume when fixed service costs, dispatches and
switches are each no greater. Concrete prices and rows are tested.
Guest instructions, image, peak RAM, latency, energy, area and lifetime
costs remain unknown. No model run or measured speed claim.

**Handoff.** Runtime should measure both queues with the same control
boundaries, retired instructions, linked image and peak RAM in isolated
QEMU. Product can replay management events separately from application
publications. Report the B age regression alongside the lower wait count.
Keep fixed four as the cost comparator. Revisit selection when a policy
can change service work, for example through discontinuous cache reuse.
