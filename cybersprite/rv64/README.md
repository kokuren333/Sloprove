# Compare signed RV64 threshold traces

From the repository root, use Python 3, local Lean 4.36.0 on PATH and
the matching prebuilt `AxiomLang.RecompileRV64` modules in the normal
Lake build tree. Each command runs [Threshold.lean](Threshold.lean)
with a 30 second timeout. No builds, downloads or guest execution.

```sh
python3 -B cybersprite/rv64/compare.py --sample | python3 -B cybersprite/rv64/compare.py
```

The first process emits a synthetic paired trace. The second reads one
UTF-8 JSON object from stdin and prints a summary, or exits 2 with a
diagnostic on stderr. The sample has eight commits, two reuse hits, one
late veto and 16 versus 10 completed block instructions. Full costs
are unknown. Use `python3 -B cybersprite/smoke.py ThresholdChecks` for
the focused suite.

## Proposed interchange for runtime/sloprove

Use the sample as a template. Limit the whole document to 262144 bytes
and each run to 1–512 calls. Use exactly the keys below, once each.
All numeric fields are integers. Encode bytes in address order as
lowercase hex with no separators.

- `format` is `rv64-threshold-v1`. The immutable `source` is
  `930570003325b500`. Each of `base` and `trial` contains `calls`
  in order and a `cost` record or null.
- Each call has a consecutive `id` starting at zero. Its `in` array is
  `[x,a1,live,fuel,reserve]`. Both runs must agree at each index.
  Supply the signed i32 value actually sign-extended in a0, unsigned
  64-bit incoming a1, boolean scratch liveness, original RV block fuel
  0–2 and a separate whole-attempt instruction reserve 0–3.
- `offer` is null on the baseline. A trial may supply null or a string
  of at most 16 characters. Only `13257500` can select the single.
  `hit` and `veto` are booleans. A veto injects a failure after staging
  a completed single and before publication.
- `done` lists completed blocks as `[hex,assignedFuel,a0,a1]` in order.
  Record registers at fallthrough. Each pair consumes two units, each
  single one, leaving zero spare. Include a discarded attempt.
  `commit` lists published effects as `[producerHex,a0,a1]`. Record
  the producer even when both register values coincide. Capture events
  independently, including every publication.

Start each call at a fresh aligned boundary. Fuel below 2 or reserve
below 2 requires empty completion and commit lists. Otherwise run the
pair alone for a missing, unknown, malformed or stale offer, live a1
or reserve below 3. Eligible trials run the single. On veto discard
the staged result, restore inputs and execute the pair. Publish only
the last completion. A retry consumes three instructions in total.

For this trace profile start cold and keep one successful decision,
keyed by the whole input array and exact offer under the fixed source.
An immediate exact repeat must report a hit and execute again. A veto,
fallback or refusal clears the slot. This conservative invalidation
rule is specific to the fixture. No external cache is imported.

## Cost records

Set both records to null when full measurements are unavailable.
Otherwise use unsigned 64-bit integers and identical measurement
boundaries from cold entry through final publication and shutdown.

| Keys | Units and scope |
| --- | --- |
| `image`, `peak_ram` | Bytes of the whole flat resident image including padding, and peak guest RAM including that image, stacks, journal and reuse state |
| `pair`, `single` | Four-byte aligned offsets from the aligned image base, disjoint and in bounds. Only a baseline omitting the single may use null for its offset |
| `dispatch`, `check`, `recovery`, `reuse`, `other` | Disjoint guest instruction counts outside the recorded blocks. Include proposal processing, rollback bookkeeping and slot maintenance. Charge boot, scheduling, observation, publication, shutdown and all remaining work to `other` |
| `total` | Independent whole-run instruction count equal to the five overhead counts plus all completed block words including retries |

`body_instructions` is ordered baseline then trial.
`overhead_at_break_even` is baseline body minus trial body. Extra
trial overhead must be strictly below this difference to save
instructions. `reported_savings` subtracts trial from baseline for
total instructions, image bytes and peak RAM separately. A negative
number means an increase. Keeping both blocks for rollback takes at
least 12 packed bytes versus 8 for the pair alone. Padding, return
paths and other code must be counted in the actual image.

## Scope

The [Lean block contract](../../spec/RecompileRV64.md) covers restricted
RV64I execution. The probe compiles the typed Mask, lifts its encoded
VM stream and compares six VM executions at three slots and six steps
with the recompiled RV blocks. The Python decoder checks instruction
fields and reconstructs expected observations. It never runs trace bytes.
The caller supplies liveness, fresh entry and complete, truthful logs.
The tool cannot establish those facts, the origin of counters, hidden
effects, partial execution after a trap, OS behavior or speed. The
trace policy and accounting have no Lean proof.
