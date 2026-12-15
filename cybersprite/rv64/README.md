# Compare signed RV64 threshold traces

For a linked COUNT_LT 7 image and monitor comparisons see the
[ELF audit](#audit-a-shared-count_lt-7-elf).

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

## Audit a shared COUNT_LT 7 ELF

Use the same prebuilt Lean modules and Python environment as above.
From the repository root, generate one synthetic input and audit it in memory.

```sh
python3 -B cybersprite/rv64/footprint.py --sample | python3 -B cybersprite/rv64/footprint.py
```

The example packs the current Lean pair and single into one 132-byte ELF.
Its 32-byte load span includes 20 bytes of zero-fill. The eight synthetic
runs count three alerts apiece. Monitor off and on leave 16 and 8 bytes
of the 64-byte budget after reservations. Actual peak RAM stays unknown.
This fixture has no boot or return code. The tool never executes ELF bytes.

### Input for runtime

Replace the first command with a producer of one UTF-8 JSON object, at most
2 MiB. Use the sample's exact keys once each. Errors exit 2 with empty
stdout. Each invocation runs the local probe once with a 30 second timeout.

| Field | Meaning |
| --- | --- |
| `format` | `rv64-count-lt7-elf-v1` |
| `elf` | Entire local ELF as lowercase contiguous hex, at most 256 KiB decoded |
| `pair`, `single` | Absolute addresses from the linker map, in that same image |
| `budget` | Available bytes for the contiguous image and extra allocations |
| `loads` | Null for layout alone or both `off` and `on` observations |

Use unsigned 64-bit integers for addresses, byte counts and counters.
The bare-metal profile accepts System V ELF64 little-endian RISC-V
executables with zero flags, a 64-byte header and 1–32 program headers
of 56 bytes. Use ordered, nonempty, disjoint, identity-mapped PT_LOAD
segments with standard permission bits. For alignment above one, supply
a power of two with congruent address and file offset. No page mapping
is assumed. NULL, NOTE, PHDR, GNU_STACK and RISC-V attributes are ignored.
Other segment types are refused. Section headers are outside the audit.

The entry word and each whole block must be four-byte aligned inside
executable file data. The audit checks both the decoded fields and exact
Lean bytes at the declared addresses. It reports file offsets and charges
the span from the lowest load address to the last memory end, including
all placement gaps. `initialized` counts file-backed bytes per load,
including padding. `zero_fill` counts only the extra memory tails.
`writable_zero` is the writable subset. This assumes one RAM region.
Separate flash and RAM, loader behavior and physical fit remain open.

### Matched load comparison

Each mode declares `stack_in_elf` bytes already in writable zero-fill,
`stack_extra` bytes reserved outside the image and `other_extra` bytes
for all remaining external reservations, including monitoring. These are
disjoint totals across tasks. The embedded stack must fit the aggregate
capacity. Actual stack placement and non-overlap need independent evidence.
The reservation charges the resident span plus both external amounts.

Each mode's `runs` holds `reference`, `fixed`, `adaptive` and `veto`.
Every run has these four fields.

- `calls` uses the trace rows above on one identical stream with dead a1,
  fuel 2 and reserve 3. Use 2–512 calls per run. Each policy must repeat
  its exact rows with the monitor on. Reference uses only pairs. Fixed
  always selects the single with no reuse slot. Adaptive and veto each
  select both forms and use the trace slot rule. Only veto discards one
  staged result and retries. Count alerts from committed a0 values only.
- `stack_used` is the observed stack high water within the combined
  stack reservation, or null.
- `peak_ram` is the peak allocated RAM including reservations and any
  transient storage, or null. It must fit the budget. Remaining bytes
  after reservations and remaining bytes at peak are reported separately.
- `instructions` is null or an independent whole-run `total` and the
  five overhead categories above plus a separate `monitor` charge
  (positive only when enabled). Use identical cold entry through shutdown
  boundaries. The sum including completed blocks must match the total.
  `minus_fixed` and `minus_off` are differences in total instructions.
  Positive means more work. Missing totals propagate as null.

This compares policies within one shared binary. A dedicated compact build
could have a different footprint. Logs, high-water observations and counters
are supplied evidence. The audit cannot establish their provenance, the
actual control flow, or execution of the surrounding counting loop.
