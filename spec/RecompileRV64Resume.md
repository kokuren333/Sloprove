# Resuming two RV64 alert streams · 2026-12-15

Can short grants, arrivals and policy changes preserve the three-peer limit,
FIFO observations and validation balance through a final veto? Predict that
retaining the next slot suffices and resetting it fails on four pending A
calls. Test whether matching the new depths pays for two policy updates
against every [fixed rotation](RecompileRV64Schedule.md).

## Sources checked 2026-12-15

- [Linux 6.16 NAPI, Datapath API](https://docs.kernel.org/6.16/networking/napi.html#datapath-api)
  limits receive work by budget and describes the ambiguity when the last
  event consumes exactly the budget. Report queue emptiness independently
  of remaining calls. Its zero-budget transmit exception and interrupt
  ownership do not apply to these synchronous calls.
- [Zephyr, Cooperative Time Slicing](https://docs.zephyrproject.org/latest/kernel/services/scheduling/index.html#cooperative-time-slicing)
  moves a yielding thread behind eligible peers and can immediately resume
  it when alone. Give an unused slot to the ready peer. Long cooperative
  computations can delay service, so measure returning quanta only.
- [Linux SCHED_DEADLINE §2.1](https://docs.kernel.org/scheduler/sched-deadline.html#scheduling-algorithm)
  decreases remaining runtime and throttles depleted tasks until
  replenishment. Keep explicit balances across pauses. Reject timer-based
  replenishment here because the RV64 block model has no clock or deadlines.

## Runtime contract

Start with an empty `Recompile.RV64.Adaptive.Schedule.Resume.Machine`.
Fixed comparators pin the initial running policy. Feed one command to
`advance` and install its returned machine once. Serialize commands between
returning fresh calls. Retain no receipt history on the guest.

* `arrive` appends one tagged request. Combined capacity 32, original at
  most eight bytes and optional proposal at most four. Probe at most nine
  and five bytes respectively. Oversize refuses admission. Within these
  bounds invalid source or fuel consumes a dispatch and publishes refusal.
* `grant` takes two trusted UInt8 amounts. Reject both if either balance
  would exceed 32. Each completed poll spends one call. A block check
  requires both caller permission and positive validation balance. Only
  actual checks debit it, including checks canceled by veto.
* `configure` observes current depths and uses the existing versioned
  add/enable transaction. Every funded attempt spends one validation,
  including rejection and rollback. With no checks left the offer is
  skipped and equal rotation restored. Neither path resets the slot.
* `poll` with zero calls suspends unchanged. With credit and no work it
  returns idle. Otherwise remove one head and advance one slot, even with
  only one ready FIFO. Inspect `Machine.drained` separately. A late veto
  clears the selector before executing the authorized reference once.

The proofs cover any finite interleaving from bounded state. `conservation`
equates each ending balance plus spending with its starting balance plus
accepted grants. `exactly_once` equates completed occurrences followed by
the pending tail with initial work followed by admitted arrivals per FIFO.
It also ties actual outputs to `Schedule.publish` on the original jobs.
`reports_eq` separately recovers the actual selector trace on credit-limited
requests. The distinction matters when a warm check lacks credit.
`signed_count` uses the [fresh-call proof](RecompileRV64Adaptive.md)
through `step_sound` and `RV64.recompile_sound`. Observe signed i32 extended
to a0, live a1 and residual fuel, or refusal. A refusal invalidates that
task's count. Exact little-endian pair at fuel 2, single at 1 only for
dead a1. No fallback execution for an invalid source.

For any interval beginning with a pending head and no service to that
queue, `peer_bound` bounds completed peer calls **plus** remaining distance
to its reserved slot by the initial distance, at most three. Apply after
each arrival or completion. No bound on waits for grants, earlier jobs
in the same FIFO or elapsed time. Assume trusted grants, immutable source,
liveness and veto inputs, single ownership and atomic state installation.
Only proposal data is untrusted. No wire decoding, physical effects,
crash recovery, concurrent publication, post-effect retry or boot proof.
The finite selector, control, slot, two balances and FIFO tails cross
commands. Offline replay, receipts and aggregate counts grow with history.

## Reproduction and result

Lean 4.36.0 passed these targeted checks.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Resume
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Resume.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Resume.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Resume.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Resume.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Schedule.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Adaptive.lean
~~~

A receives [INT32_MIN, 7, 6, INT32_MAX], B receives [0, −1]. Grant two
checks. Observe 4:2 for demand mode, poll without call credit, then grant
one call and poll twice in separate rounds. At exact exhaustion 3:1 remain.
Append [8 through 14, 1] to B, grant one check and observe 3:9. Repeat
the suspended poll then twelve one-call rounds. All rows drain at zero
call credit with counts **2 and 3**. One block validation and twelve hits
including any veto. Demand spends both other checks. Fixed retains two.
Resetting to slot one before every command delays B by four A calls.
The fixture compares ordered inputs, observations, signed arithmetic,
encoded AxiomVM (three slots, six fuel), both eligible RV64 blocks and
selector results. Controls include credit overflow, 32/33 requests, size,
bad policy version, policy veto, empty wallet, withheld permission, live
scratch, wrong threshold, truncated original, low fuel and veto on check
and on final reuse.

Use the [prior tariff](RecompileRV64Schedule.md) plus one screen per
command, including arrivals, grants and suspended polls. Fixed uses 46
commands, demand 48. Each demand update adds 2 observation, 2 event
screens, 5 validation and 3 activation. Dispatch costs 3, task change 4.
Selector prices for setup, word, dispatch, validation, reuse and recovery
are (4,10,2,8,2,5). `break_even` compares saved word charges plus the
alternative scheduler cost against actual scheduler and selector overhead.
Use the same arrivals and eligibility when supplying the alternative cost.
The clean immutable compact comparator pays one initial check and runs
14 singles. It cannot honor a veto alone and is excluded from that column.
The pair uses 28 words. Selector uses 15 clean and 16 with final veto.

| Rotation | Peak peers | Changes | Scheduler | Pair | Compact clean | Selector clean | Selector veto |
|---|---:|---:|---:|---:|---:|---:|---:|
| Fixed 1:1 | 1 | 7 | 116 | 396 | 264 | 330 | 345 |
| Fixed 3:1 | 3 | 3 | 100 | 380 | 248 | 314 | 329 |
| Fixed 1:3 | 3 | 7 | 116 | 396 | 264 | 330 | 345 |
| Demand | 3 | 7 | 142 | 422 | 290 | 356 | 371 |

Demand loses 26 control units and 16 change units to fixed 3:1. No
repetition of this cold fixture recovers that premium. Fixed equal
reduces peak wait. These are illustrative transition costs. No measured
latency, instruction, image, peak RAM, energy, model or lifetime result.

**Handoff.** Runtime can replay the same grants, tags, depths, wallet
balances and final veto in isolated QEMU. Compare fixed 3:1 and equal,
including admission, checks and recovery in retired instructions. Record
image and peak RAM separately. Product can expose both drained and credit
fields. Report the loss and the reset counterexample. Revisit depth-based
selection when changing service costs can offset the control premium.
