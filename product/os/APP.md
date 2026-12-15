# Count signed stream alerts offline

## Create and replay a rolling alert app

Run from the repository root with installed Lean 4.36.0, Python 3.8+,
a writable `product/` and a dedicated Unix pipe with `select.poll`.

```sh
printf '%s\n' 'p1:00000004:x<7' | python3 -B product/os/app.py predicate-roll 00000004 7 6,6,7,7,7,7,7,7,7,7,6,6 0,2,4 --proposal
```

Read the preview on stderr before simulated activation. It shows
`x < 7` on signed i32 input, a Bool result, integer mask, effects
`[]`, both checked blocks and the caller's window policy. Count alerts
in the eight samples beginning at each of 0, 2 and 4. The first two
sixes leave at start 2. Two new sixes enter at start 4. Only
`selected.counts` on stdout records the ordered publications.

| Flags after `--proposal` | Exit | Counts | Attempts | Final plan | Trial units | Best fixed |
| --- | ---: | --- | ---: | --- | ---: | ---: |
| None | 0 | [2, 0, 2] | 3 | ROLL compact | 171 | 166 |
| `--veto 2` | 1 | [2, 0, 2] | 4 | DIRECT original | 237 | 232 |
| `--veto 2 --fail-retry` | 2 | [2, 0] | 4 | null | 236 | 231 |

`app.py predicate-roll GEN 7 CSV STARTS [--proposal] [--veto INDEX [--fail-retry]]`

- Pin an eight-digit lowercase hex generation, threshold 7 and 8–64
  canonical signed i32 samples in at most 767 CSV bytes. STARTS is
  `all` or 1–57 strictly increasing full-window starts in at most
  160 bytes. See [ROLL inputs](ROLL.md#local-contract).
- Use the [p1 format below](#create-an-app-from-one-compact-axiomlang-predicate)
  with at most 18 bytes including optional LF and one second through
  EOF. No proposal can set width, starts, lifecycle or faults. A match
  stages and enables ROLL at zero and reverts after the final count.
  Remove the pipe and `--proposal` for compact DIRECT. A rejected offer
  also runs compact DIRECT with zero activations and exit 1.
- INDEX is a zero-based request ordinal. At ordinal 2 the fixture flips
  the private count at start 4 from 2 to 3. Replay clears the slot and
  cache and retries once in the same dispatch by direct original-pair
  recount. A successful retry publishes once and keeps DIRECT original
  for later windows. A second flip records both `mismatches` and stops
  with `retry_failed`. See `proposal_error` for any earlier refusal.

[Lean](Stream.lean) runs the same predicate checks as below and sums
every full window from the original RV64 trace. The host independently
recounts and checks all sums, including skipped starts, before and after
preview. Each trial checks its private result against the corresponding
Lean count. The [ROLL ledger](ROLL.md#execution-and-costs) applies with
one recovery unit per mismatch. A failed retry incurs both lookups and
checks with no commit or yield for that window. Fixed stride two wins
all three comparisons. These are modeled operations, with at most
58 attempts per trial. The [fixture](os1.json) keeps the `os1` plan
format. Recovery and publication are host simulations outside the
block proof. No guest, persistence or transport is involved.

## Create an app from one compact AxiomLang predicate

Run from the repository root with Python 3.8+, installed Lean 4.36.0
and writable `product/`. The caller pins the generation, threshold
and stream. Generate the proposal first, then send it on a dedicated
Unix stdin pipe with `select.poll` support. Close the writer promptly.

```sh
printf '%s\n' 'p1:00000001:x<7' | python3 -B product/os/app.py predicate 00000001 7 -8,-1,0,6,7,8 --proposal
```

Before simulated activation, stderr shows the checked review. Read
`x < 7` as a Boolean test of signed i32 input x in Int slot zero.
The app counts `if x < 7 then 1 else 0`. Its allowed effects are
`[]`. The host owns all scheduling, counting and publication.
Stdout repeats the review alongside the plan and trace. Read the six
`selected.trace` bits in order to get **111100**, four alerts.
The proposed app costs 48 modeled units against 37 fixed compact.

`app.py predicate GEN CUT CSV [--proposal] [--veto INDEX [--fail-retry]]` uses the
[same caller limits](#independent-inputs) on GEN, CUT, CSV and INDEX.
Use a fresh eight-digit lowercase hex generation when changing the task.
Allow a cutoff from −64 to 63 and 1–64 signed i32 samples in at most
767 CSV bytes. Each dispatch handles one fresh call with dead a1.
There are no monitor requests. A veto permits one private retry.

- Remove the pipe and `--proposal` to run only the pinned requirement.
  Append `--veto 3` to the example for seven attempts, six publications
  and rollback to the original pair. No earlier bit is republished.
- Append `--veto 3 --fail-retry` to test failure of that retry.
  Only the caller can set these flags. The fixture flips each private
  result at index 3 before comparing it with the signed requirement.
  The host clears the slot after the first mismatch. The second ends
  the trial with exit 2, `reason` set to `retry_failed` and a null plan.
  Any earlier offer error appears in `proposal_error`. The review
  remains a record of eligibility before replay.
- The local `p1` profile accepts exactly `p1:GEN:x<CUT` in ASCII with
  one optional final LF and EOF. Use canonical decimal as below. Limit
  the entire record to 18 bytes. Byte 19 detects overflow.
  No spaces, nesting, extra fields,
  instructions or effects are expressible. See the [fixture](os1.json).
- The host gives all fragments and EOF **one second total** from the
  start of intake. Even a complete line with an open writer expires.
  The reader uses nonblocking reads and restores the descriptor mode.
  Expiry gives `proposal_timeout` and an unavailable polling interface
  or read error gives `proposal_io`. Both discard all proposal bytes.
  The launcher checks the pinned requirement with Lean before returning
  fixed compact fallback (exit 1). If checking fails, it returns no
  plan (exit 2). The usual veto rule still applies.
- A stale, malformed, oversized or unsupported record has no decoded
  expression in the preview. A different valid cutoff shows both
  expressions and a distinguishing input. Both refusals leave fixed
  compact replay in place. The preview's blocks always serve the pin.
  A failed reference or changed review stops replay with no plan.
  Exit codes follow the table below. Eligibility precedes any veto.

The deadline applies only to `p1` intake. Scheduling can delay wakeup.
It gives no hard time bound for storage I/O, building imports, Lean
checking, output or the whole command. The modeled units exclude the
wait. The older scheduling proposal formats retain their own EOF rules.

[The launcher](predicate.py) extracts one integer. [Lean](Stream.lean)
constructs the three-node `Raw.lt (.var 0) (.litInt cut)`, checks
`infer [.int]` with expected Bool and checks erasure. The six-node
integer mask must match `Mask.source` at that cut. Lean recovers the
compiled Mask from at most 96 bits and checks exact intent before
executing the selected encoding with three slots and six steps per
sample. It checks both RV64 forms as [below](#execution-and-recovery).
The launcher compares the regenerated source to the entire record
apart from LF. It checks the policy, both words of the pair, the single,
fuels and both traces against the pin before and after preview.
The host checks exact field names, list lengths, types and values.
For example, fuel and trace bits must be integers and eligibility must
be Boolean. A changed artifact gives `inconsistent_reference`. A changed
preview gives `inconsistent_review`. Both stop before activation with
exit 2 and no plan. These fields are internal to the host.

This is a product-local source profile. The result keeps `os1` plans,
with COOP batch 1 on admission and FIXED batch 1 on fallback. Neither
the existing `os1` offer format nor the lower-level host plan accepts
`p1`. No research framing module, guest transport or persistent state
is included here. The empty effects list describes this fixed expression
shape. It supplies no OS isolation guarantee. A mistaken caller intent
remains possible even if all checks pass.

### Check the committed prefix

Read only nonempty `selected.trace[].bits` as publications. In the
two-fault example, `selected.mismatches` records the compact and original
results changing from 1 to 0. Both attempts at index 3 have empty
publication fields. Replay stops there. The three earlier alerts remain
visible in the report. Lean still checks both full traces before replay.

| Caller flags after `--proposal` | Exit | Attempts | Published bits | Trial units | Best fixed units |
| --- | ---: | ---: | --- | ---: | ---: |
| None | 0 | 6 | `111100` | 48 | 37 |
| `--veto 3` | 1 | 7 | `111100` | 54 | 46 |
| `--veto 3 --fail-retry` | 2 | 5 | `111` | 40 | 32 |

Compare costs within each row. Fixed trials receive the same faults
and stop at the same boundary. The terminal row charges both failed
attempts, one recovery unit for rollback and one for refusal. At most
65 attempts occur per trial, including the single retry. This simulation
has no durable state or automatic resume.

## Propose a scheduling policy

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
| 2 | Invalid requirement, usage, reference failure or failed predicate retry. No plan. |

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
