# Schedule two rolling alert queues offline

Run from the repository root with installed Lean 4.36.0, Python 3.8+
and writable `product/` for temporary imports. This host replay needs no
model, guest or network. The proposal below is synthetic.

```sh
printf '%s\n' 'os1:00000008:COUNT_LT:7:ROLL:8' | python3 -B product/os/app.py fair-roll 00000008 7 6,6,7,7,7,7,7,7,7,7,6,6 0,2,4 0,1,3 0A3,0B3 0add,0enable,1disable,3enable,6revert --proposal
```

Expect six publications. Queue A counts **2, 0, 2** and B counts **2, 1, 1**.
The enabled option costs 382 modeled units against 329 for the best fixed
choice. Append `--veto A:2` to discard the last A update at tick 5.
Expect seven attempts, the same six publications and exit 1. Drop the pipe
and `--proposal` for deterministic compact recounts. The regression command
is `python3 -B product/smoke.py`. See `fair_roll` in the
[machine-readable fixtures and limits](os1.json).

## Learn across two phases

Run one offline session with a synthetic proposal and 32 signed samples.
Both jobs have nine windows. After four invocations the queues exchange
their start lists for four more. The phase length belongs to the operator.

```sh
printf '%s\n' 'os1:0000000a:COUNT_LT:7:ROLL:8' | python3 -B product/os/app.py fair-roll 0000000a 7 6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7,6,7 0,3,6,9,12,15,18,21,24 0,1,2,3,4,5,6,7,8 0A9,0B9 0add,0enable,18revert --session 4 --proposal
```

Expect **144 published counts of four**. Before replay the launcher prints
the decoded mask, pinned intent, sum width, permitted effects (none),
eligibility and both checked blocks as JSON on stderr. A missing or
undecodable offer has a null expression. The final stdout report repeats
this under `review`. Only the complete final report gives the outcome.
The learned policy costs 8,267 modeled units against 7,920 fixed.
Removing the pipe and `--proposal` costs 8,768 with compact direct service.
Append `--veto A:8` to the proposal run for a private original recount
at tick 15 of invocation eight and exit 1. There are 145 attempts,
144 publications and no preference changes on the vetoed invocation.

Place `--session N` before any other flags. N is one digit from 1 to 4.
Both lists must have equal length. Use exactly `0add,0enable,Trevert`
where T is their combined length in canonical decimal. Each invocation
starts at tick zero with the same releases, samples and controls. A veto
applies only in the last invocation. All other input limits below apply.
Omitting `--session` preserves the single trial, including staged controls.
The proposal format and 33-byte limit are unchanged.

The simulator checks the pinned threshold, width, wait, exact block
bytes and fuel at every invocation, reusing one Lean reference computed
for this stream. The new session starts both jobs at stride2 only
with an eligible offer. The first attempt for each job always recounts
eight samples. Fixed and learned reuse seed every miss. Session mode
disables lookahead. With no eligible offer the selected service
stays direct and learns nothing.

After a successful invocation, score each job separately from its
completed starts. Let n count windows, a count gaps of one and b count
gaps of two. The table gives savings over compact direct service.

| Option | Modeled savings |
| --- | ---: |
| direct | 0 |
| rolling | 18a − (2n + 1) |
| stride2 | 18a + 12b − (2n + 1) |

Each avoided call saves a load, instruction and addition. Reuse costs
n probes, n stores and one clear. Other service charges are common
within this decision. Pick the first maximum in table order for the
next invocation. The fifth invocation still uses direct A and rolling B.
Invocations six through eight use rolling A and direct B. A veto discards both jobs'
observations and preserves the last completed choices until session end.
No cache, gap count or preference survives process exit.

The [cost model](#costs-and-bounds) adds one queue reset per invocation
for every trial. Learning charges one preference read and observation
reset per job, one observation per publication before rollback and,
on success, two scores and one preference write per job. This includes
the last successful invocation. Admission and offer checks recur each
time. See `selected.invocations` for policies used, retained choices,
counts and traces. Compare `selected.prefix_units` with each of the
72 `fixed[].prefix_units` arrays. Each fixed row keeps its configuration
across the exchange. `prefix_best_indices` uses zero-based row numbers.
`prefix_delta_units` subtracts the lowest cumulative cost at each prefix.

At most eight invocations give 912 publications, 913 attempts and
29,216 modeled block instructions **per trial**, including checks.
Two three-way choices fit in four bits across invocations. During
service two previous starts and four gap counters fit in six bytes
in addition to the two rolling pairs. These are possible payload
sizes. Host diagnostics keep selected traces and fixed summaries
separately and never supply observations. No packed implementation,
guest memory measurement or cross-process storage is provided.

## Pinned input and eligibility

`app.py fair-roll GEN 7 CSV STARTS_A STARTS_B ARRIVALS CONTROLS [--session N] [--proposal] [--veto JOB:INDEX]`

The operator supplies all arguments. The proposal can describe only the
existing COUNT_LT app and ROLL option. The operator chooses the FAIR
profile, workload, actions and fault independently.

- Use a fresh eight-digit lowercase hex GEN for each change of profile,
  intent, inputs or build. There is no authentication or generation history.
- Both jobs read the same 8–64 signed i32 samples. Use canonical ASCII
  decimal CSV up to 767 bytes. Each full window counts values strictly
  below 7 in eight consecutive samples.
- Each [ROLL start list](ROLL.md#local-contract) is independent. Use
  `all` or 1–57 strictly increasing zero-based offsets in 0 through
  sample count minus 8, comma separated, up to 160 bytes per job.
- Follow the [FAIR release and action syntax](FAIR.md#inputs-and-authority).
  Ticks count published **windows** across both jobs. Supply 1–16
  reachable releases in order, up to 111 bytes. For example, `1B4`
  releases B's next four windows after one publication. Totals must
  match each job's own list length. At each tick process releases first,
  then up to eight ordered actions per invocation, up to 79
  bytes. Use `-` for none. Start and end empty. Only an admitted offer
  permits actions. Every action ends a grant and clears both saved pairs,
  even a disable and enable at the same tick.
- Only `--proposal` reads stdin. Supply one finite ASCII
  `os1:GEN:COUNT_LT:7:ROLL:8` with optional LF then EOF. At most 33 bytes,
  with byte 34 detecting overflow. An open pipe can block. A FAIR offer
  or appended stride is invalid. Admission alone leaves the slot empty.
- A veto names A or B and its zero-based **request ordinal**. In the
  example A:2 targets start 4. Its global tick can differ by policy.

Exit 0 gives the admitted plan or the compact DIRECT default with fixed
grant cap 2. Exit 1 gives the same default for a refused proposal or the
original pair with fixed direct service after a veto. An earlier refusal
reason takes precedence. Exit 2 means invalid pins or unavailable or
inconsistent reference, with no plan. Discard incomplete reports.
A guest must still check eligibility against its own requirements and
linked options. There is no transport or deployment.

## Replay and recovery

[Stream.lean](Stream.lean) checks the typed Mask and width, calls
`Recompile.RV64.recompile` at fuel 2 with dead a1, executes both blocks
on sign-extended inputs and sums the original bits at every full start.
The host checks these results against the signed CSV. Only the
[fresh block contract](README.md#scope-and-trust) has the cited local
proof. Intent, scheduling, cache updates, recovery and costs remain
outside that proof.

[FAIR dispatch](fair.py) prefers A initially and the other ready job
after each grant. While enabled, grant 4, 1 or 2 windows for zero, one
or more than one ready peer windows respectively. Poll after each
publication. A ready job waits at most two peer publications, regardless
of the grant. This bounds neither time nor the delay behind its own FIFO.

[Combined replay](fair_roll.py) keeps one volatile start and count per
job. On a hit, [ROLL](roll.py) subtracts departing bits and adds entering
bits for strides one and two. On a miss, recount all eight. In the
single adaptive trial, seed only if the next pinned start of that job
is within two positions.
This can inspect a start before release. There is no arrival prediction.
Only an accepted result can populate a cache. Every attempt must agree
with the Lean original count, even if a veto is scheduled.

A veto clears both caches and the slot, cancels later controls, and
retries the same job and ordinal privately by a direct original recount.
No release, wait counter, publication or cursor moves during retry. End
the grant after publishing once. Continue with original direct and cap 2.
In the report, `trace[].items` describes first attempts, `previous` is
the same job's saved start before the attempt, `retry` gives the
replacement, and `counts` contains published values only.

## Costs and bounds

Compare 72 fixed choices under the same releases, wait guard, checking
and veto rules. Cross both blocks with caps 1–4 and independent A and B
policies of direct, adjacent only (`rolling`) or strides one and two
(`stride2`). Fixed reuse always seeds a miss. Fixed rows avoid optional
actions and offers. The report keeps summaries and the first cheapest
fixed trace. `delta_units` is selected minus this hindsight minimum.

One unit each covers admission, offer check, lifecycle action, release
group, dispatch, block lookup per grant and retry, adaptive grant choice,
lookahead, poll, probe, store, clearing a valid pair including at trial
end, sample load, modeled block instruction, addition or subtraction,
result check, recovery, publication and yield. Each attempt includes
eight extra original predicate evaluations with loads and additions for
checking. The host reuses precomputed Lean traces. The model excludes
host imports, testing alternatives and JSON output. [Evidence](../EVIDENCE.md)
gives separate end-to-end launcher observations.

At most 114 grants and publications, 115 attempts and 3,680 modeled
block instructions per invocation including checks. Packed payloads need at
most 256 sample bytes, 114 start bytes and four cache bytes with a
reserved invalid start. The RV64 blocks total 12 bytes. These sizes
exclude scheduling state, releases, actions, code surrounding the blocks,
stack, alignment and host diagnostics. No persistent state, guest image,
RAM, instruction retirement or latency measurement.
