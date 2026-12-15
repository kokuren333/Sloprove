# Replay two signed alert queues offline

Run at the repository root with installed Lean 4.36.0, Python 3.8+ and
writable `product/` for temporary imports. The stdin example is synthetic.
No model, guest or network is required.

```sh
printf '%s\n' 'os1:00000002:COUNT_LT:7:FAIR:2' | python3 -B product/os/app.py fair 00000002 7 -8,-1,0,6,7,8 0A4,3B1,4B5,6A2 0add,1enable,2disable,3enable,9revert --proposal
```

Look for `selected.alerts` of four each, two activations, one wait guard
stop and an empty final slot. The staged run costs 26 more modeled units
than the best fixed policy. Append `--veto A:3` to see a private retry at
tick 4, 13 attempts, 12 publications and exit 1. Remove the pipe and
`--proposal` for the fixed default. Run `python3 -B product/smoke.py`
for regression checks. [Machine-readable fixture](os1.json) under `fair`.

## Inputs and authority

`app.py fair GEN 7 CSV ARRIVALS CONTROLS [--proposal] [--veto JOB:INDEX]`

The caller pins all arguments. The optional proposal can only describe
the app and the scheduling option. No model text becomes flags, code,
control events or releases. As in the [single stream launcher](APP.md),
use a fresh eight-digit lowercase hex generation when requirements or
builds change. No authentication or generation history is provided.

- Both jobs consume the same 1–64 signed i32 samples in FIFO order.
  CSV is at most 767 bytes. Use canonical ASCII decimal integers.
  Each job counts samples strictly below 7.
- A tick is the total number of published samples across both jobs.
  ARRIVALS lists up to 16 comma-separated releases in tick order,
  at most 111 bytes. `3B1` makes the next sample of B ready after
  three publications. Positive release counts must sum to the stream
  length for each job. Each tick must be reachable using prior releases.
- CONTROLS is `-` for none or up to eight comma-separated actions in
  tick order, at most 79 bytes. Ticks range from 0 through twice the
  stream length. At a tick, process arrivals then actions in listed
  order. An action ends the current grant. `add` fills an empty slot,
  `enable` activates a staged option, `disable` returns it to staged,
  and `revert` clears either occupied state. Require a legal sequence
  ending empty. Without an admitted offer, ignore these actions.
- Only with `--proposal`, read one finite ASCII
  `os1:GEN:COUNT_LT:7:FAIR:2` with optional final LF and EOF.
  The shared os1 reader caps the record at 33 bytes, reads byte 34
  to detect overflow and can block on an open stream. The 2 bounds
  intervening peer publications. The single-stream COOP offer is
  ineligible here. Neither admission nor staging enables the policy.
- JOB is A or B and INDEX a zero-based sample index in that job.
  The same job and index can occur at different global ticks under
  different policies. A veto discards its tentative bit, clears any
  slot, cancels all later controls and retries once on the original
  pair before publishing. Arrivals and cursors stay put during retry.
  End that grant and use fixed 2 with the original pair thereafter.

## Reading the replay

The [Lean entry](Stream.lean) checks the proposed Mask against pinned
intent, recompiles the original pair and evaluates both blocks for each
sample. [Replay](fair.py) reuses these traces for both queues. The caller
assumes fresh aligned entries with sign-extended i32 input and dead a1.
The [block proof and exclusions](README.md#scope-and-trust) apply.
The scheduler, operator, retry and cost model have no Lean proof here.

Start with A preferred. After a grant prefer the other queue whenever
ready. At dispatch, an active FAIR policy grants 4, 1 or 2 samples for
zero, one or multiple ready samples in the other queue. The default is
fixed 2. All policies yield on an empty queue and poll after each commit
so that a continuously ready queue waits at most two peer commits, even
for arrivals inside a grant. Individual samples may wait longer behind
earlier items in the same queue. `guard_stops` counts grants cut
short solely by this check. A grant's `first` and `bits` give consecutive
publications for its job. Its `block` names the first attempt. The
`retry` record identifies the replacement for a vetoed last attempt.

Exit 0 returns the checked option for replay, or the default without an
offer. The final state is separate from the plan. Exit 1 returns the
fixed fallback on proposal refusal or rollback, with the earlier
refusal reason taking precedence. Invalid pins or a failed reference
give exit 2 and no plan. Discard missing or inconsistent output.
Only local simulation is intended. A guest must independently check
eligibility against its own pins and linked options.

## Comparison and bounds

Each fixed row uses a constant grant cap 1–4, the same wait guard,
arrivals, fault and recovery rule, and either block. Fixed rows have
no optional offer or lifecycle interruptions. `best_fixed` uses hindsight.
`delta_units` is selected minus best. One unit each covers admission,
optional proposal check, lifecycle action, release group, dispatch,
block lookup including retry, adaptive decision, poll, modeled block
instruction, prepublication check, commit, yield and recovery. Later
compact grants count as reuses and still pay for lookup. Host builds,
Lean checks, comparison search, diagnostics and JSON lie outside this
proxy. [Evidence](../EVIDENCE.md) reports separate host observations.

Per trial, at most 128 grants, 129 attempts and 258 modeled block
instructions. The two blocks occupy 12 bytes and one shared packed
stream up to 256 bytes. These are payload sizes only. Python retains
both execution traces and nine trial histories, with the best row
repeated in JSON. No persistent state, guest image, RAM, timing or
transport compatibility measurement.
