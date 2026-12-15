# Count signed stream alerts offline

For two queues of eight-sample windows, start with
[ROLL 8 on FAIR 2](FAIR_ROLL.md). [ROLL 8](ROLL.md) also runs one list
of windows and [FAIR 2](FAIR.md) schedules individual samples.
The COOP profile below runs one stream.

From the repository root, run this development simulation with Python 3.8+
and installed Lean 4.36.0. It builds local imports in writable `product/`
on each launch. No model, network, device, persistent cache or install.

```sh
printf '%s\n' 'os1:00000001:COUNT_LT:7:COOP:4' | python3 -B product/os/app.py 00000001 7 -8,-1,0,6,7,8 4 2 110000 --proposal
```

The requirement counts samples strictly below 7. Expect **four alerts**,
bits `11` then `1100`, monitor waits of 2 and 1 attempts, and a cleared
extension slot. The offered policy loses to fixed batch 2 by eight
[operation units](#reading-costs). Acceptance means eligible for this
simulation. There is no performance gate or deployment.

Remove the pipe and `--proposal` for the deterministic baseline. Append
`--veto 3` to the example to discard the tentative fourth result and retry
it once. Run `python3 -B product/smoke.py` for the full product tests.

## Independent inputs

`app.py GEN CUT CSV CAP DELAY READY [--proposal] [--veto INDEX]`

- The caller owns all arguments. GEN has eight lowercase hex digits. Assign
  a fresh generation for any changed requirement, workload, policy bound or
  build. There is no history or authentication. CUT is −64 through 63,
  matching the existing typed Mask. CSV holds 1–64 signed i32 decimal
  samples, at most 767 ASCII bytes. Use canonical integers without plus,
  leading zeros, negative zero or spaces.
- CAP and DELAY are each 1–8. READY has one bit per sample. A 1 releases
  one budget monitor request immediately before that sample's first
  attempt. DELAY bounds comparison attempts through service at the next
  yield, including any failed attempt. This unit excludes dispatch time.
  INDEX is a single zero-based sample index controlled by the tester.
- Only with `--proposal`, read a finite ASCII
  `os1:GEN:COUNT_LT:CUT:COOP:BATCH` on stdin. One optional final LF.
  Maximum 33 bytes including LF, reading byte 34 detects overflow.
  An open stream can block until EOF. BATCH must be 1 through CAP.
  The only offered fields are the version, generation, application,
  threshold, scheduler kind and batch. Never turn generated text into
  arguments, code, instructions or commands.

One JSON report includes the separately pinned `intent`, compact `plan`,
the `selected` trial and fixed comparisons. See [os1.json](os1.json) for
the interchange fixture, rejection examples, limits and proof scope.

| Exit | Meaning |
| --- | --- |
| 0 | Admitted trial. Without an offer use fixed batch min(CAP, DELAY) and the compact block. |
| 1 | Refusal. Invalid offers use the same default. A veto returns fixed scheduling and the original pair. |
| 2 | Invalid requirement, usage or reference failure. No plan. |

`matched` records offer agreement before a veto, or null without an offer.
An earlier proposal error takes precedence over rollback in `reason`.
The trace records what was tried even when the final plan is fallback.
A normal trial tears down the slot after the last commit. The returned
plan describes the accepted configuration for replay. Consumers must
discard incomplete reports and independently check eligibility against
their own intent, generation and linked options before any use.

## Execution and recovery

[Stream.lean](Stream.lean) compiles the proposed Mask through AxiomVM,
recovers it from the encoding and compares it to the independent Mask.
A mismatch recompiles the pinned intent. The launcher also checks the
literal threshold match, even if both cuts agree on all samples.
Lean emits the original pair, runs `RV64.recompile` at fuel 2 with a1
dead, checks the exact single and fuel 1, then evaluates both with
`RV64.exec` for every sample at fresh entry. It checks both registers
with initial a1 = 100 and remaining fuel zero. The host independently
checks both bit streams against signed comparisons.

[Replay](schedule.py) consumes those two traces. One slot stages the
checked extension. Add and enable occur at cursor zero. COOP yields
after BATCH attempts, when the oldest pending request reaches DELAY, on
a veto or at end of input. Each yield drains all pending requests, up
to eight. The monitor records waits and rejects an overrun. A veto
discards only the current unpublished bit. The slot is disabled and
cleared before retry at the same cursor. The original pair and default
quantum serve the remaining stream. No second peer release occurs on
retry. At normal completion disable and revert also clear the slot.
The harness checks the ordered index and bit of every publication.

## Reading costs

Both blocks compete at every fixed batch from 1 through CAP that meets
DELAY on the pinned releases without relying on a veto. This gives
fixed scheduling advance knowledge of the whole trace. A veto shortens
the current batch and switches all trials to the same recovery rule.
The default is safe for any release pattern. `delta_units` subtracts
the best eligible fixed total from the selected total.

The ledger charges one per admission, extra proposal check, lifecycle
transition, dispatch, block lookup, cooperative poll, modeled block
instruction, prepublication check, commit, yield, serviced request and
recovery. A failed attempt incurs block steps and a check. All retry
work is charged. `compact_reuses` counts later compact dispatches in the
same run, already charged a lookup. Each row represents one trial.
Equal event weights are a sensitivity experiment. Only `block_steps`
counts RV64 instructions in the restricted model. Host compilation,
trace generation, comparison search, JSON and process startup are
outside that sum. See [host measurements](../EVIDENCE.md).

The two blocks occupy 8 + 4 code bytes. Input values would take at most
256 bytes as packed i32s and READY eight bytes as a bitset. These are
payload sizes. Python buffers both traces and diagnostics. Guest image,
stack, RAM, instruction overhead and elapsed time remain unmeasured.

[Block assumptions](README.md#scope-and-trust) still apply. The existing
[proof](../../proofs/AxiomProofs/RecompileRV64.lean) covers the restricted
fresh block. Intent accuracy, aggregation, parsers, scheduling, service,
publication, veto, reuse and costs are outside it. Only the development
host runs Python and Lean. There is no guest implementation in this lane.
