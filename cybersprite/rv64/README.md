# Compare signed RV64 threshold traces

Start with [the cold boot](#boot-the-compact-predicate) for the local
source, intent, machine bytes, memory and recovery check. The
[host replay](#replay-one-compact-predicate) also works without QEMU.

For a linked COUNT_LT 7 image and monitor comparisons see the
[ELF audit](#audit-a-shared-count_lt-7-elf),
[stack evidence](#compare-stack-evidence-under-changing-load),
[MCU budgets](#audit-flash-and-sram-separately),
[two interleaved ROLL 8 jobs](#audit-two-interleaved-roll-8-jobs) and
[preferences across calls](#check-per-job-retention-and-reset).

From the repository root, use Python 3, local Lean 4.36.0 on PATH and
the matching prebuilt `AxiomLang.RecompileRV64` and `AxiomLang.Surface` modules in the normal
Lake build tree. Each command runs [Threshold.lean](Threshold.lean)
with a 30 second timeout. Only the cold boot and its tests need QEMU.

```sh
python3 -B cybersprite/rv64/compare.py --sample | python3 -B cybersprite/rv64/compare.py
```

The first process emits a synthetic paired trace. The second reads one
UTF-8 JSON object from stdin and prints a summary, or exits 2 with a
diagnostic on stderr. The sample has eight commits, two reuse hits, one
late veto and 16 versus 10 completed block instructions. Full costs
are unknown. Use `python3 -B cybersprite/smoke.py ThresholdChecks` for
the focused suite.

## Boot the compact predicate

From the repository root with local `qemu-system-riscv64` on PATH
(tested on 10.2.1), run

```sh
printf '%s' 'v1 i32->bool x<7' | python3 -B cybersprite/rv64/boot.py
```

The [host replay](#replay-one-compact-predicate) runs first. The same
26-byte limit, canonical ASCII grammar, independent intent, policy and
block budgets apply. Only the exact 16 bytes above are eligible.
No model, parameters, guest source or instruction input. A failed check,
tool failure or timeout exits 2 without a JSON report. By default,
exit 0 means all five comparisons passed, including the expected refusal.

[boot.py](boot.py) places the Lean output in a fixed flat caller,
decodes it, checks the slots and pins the SHA-256 of all 36 words before
each run. The QEMU generic loader sets PC and writes little-endian
values up to eight bytes directly into emulated RAM. Each case starts
fresh on one TCG virt hart with 32 MiB, no BIOS, disk, NIC or monitor,
and a ten second timeout. There is no guest toolchain or model.

| Offset from entry | Bytes | Purpose |
| ---: | ---: | --- |
| 0 | 144 | Code including single at 56, pair at 64, no padding |
| 144 | 32 | Eight signed i32 inputs supplied by the fixture |
| 176 | 8 | Local dispatch mode and one fault bit per attempt |
| 184 | 8 | Reserved for alignment to the 16-byte stack boundary |
| 192 | 256 | Reserved stack including the low 16-byte guard allowance |

Flash here charges the complete executable. External inputs and test
controls arrive directly in SRAM. This map has no startup copy and
differs from the synthetic ELF below. SRAM reserves 304 of 320 bytes.
Adding the 32-byte monitor fails preflight at 336. The stack pointer
is set directly to offset 432, a 16-byte displacement from the top.
Only trial paths use the four-byte slot there. The loader seeds it
with zero, a sentinel specific to the nonzero stream with distinct
first two values. Require reset s3 = 0. No guard readback, stack fill
scan, total RAM peak, hardware memory protection or proved RAM bound.

Read `runs[case].attempts` as arrays of input index, block steps, a0
and a1 at fallthrough, then private a0 after fault injection. One step
identifies the single and two the pair. Trial uses the pair first.
On repeats it reuses the choice and recomputes the bit. Only a
successful stream reaches the harness UART store. Veto disables reuse,
returns to the pair and reloads the same input once. A second failed
check exits without publishing. Selection is volatile within one boot.

`-accel tcg,thread=single,one-insn-per-tb=on -d cpu,nochain` exposes
pre-dispatch frames. Compare every PC through the successor of the
finisher store. Count the path from entry through that store, including
the caller checks and fault instrumentation. Exclude the final WFI.
Consecutive identical entry PC and integer registers count once,
with duplicates recorded in `entry_repeats`. Refuse other repeated
PCs without a successor change. Trace parsing accepts at most 192
frames and 512 KiB after capture. Host peak memory is unmeasured.

| Case | Block | Dispatch | Reuse | Check and fault | Recovery | Total | Minus fixed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| fixed | 8 | 40 | 0 | 40 | 0 | 123 | 0 |
| reference | 16 | 40 | 0 | 40 | 0 | 131 | 8 |
| adaptive | 9 | 47 | 28 | 40 | 0 | 159 | 36 |
| veto | 11 | 52 | 28 | 45 | 3 | 174 | 51 |
| refuse | 11 | 52 | 28 | 45 | 4 | 170 | — |

Totals also include five startup, 24 accumulation, two publication
and four shutdown instructions. Refusal has 21 accumulation and
zero publication. The retry contributes to each applicable category.
These observations compare policies in the same image. They exclude
host elaboration, image binding and loader setup. They establish no
speedup, target timing, general OS properties or sibling integration.
Run `python3 -B cybersprite/smoke.py PredicateChecks` for the controls.

### Sweep every eligible rollback

```sh
printf '%s' 'v1 i32->bool x<7' | python3 -B cybersprite/rv64/boot.py --sweep
```

This runs 17 fresh boots serially with the same source and per-boot
limits. The three clean controls run once each. The first sample uses
the pair. At each zero-based index i from 1 through 7, `veto_i` flips
the single's private bit with mask 1 << i and `refuse_i` also flips
the pair retry with mask 3 << i. Index 7 keeps the names `veto` and
`refuse`. The host fixes the schedules. No mask or index is accepted
from stdin or the command line.

Each run reports `fault_index`, `fault_mask` and the remaining mask
at shutdown (`remaining_mask`, always zero). Compare the per-attempt
mask against the expected flip at that sample and retry. Check s0–s3
at every dispatch from the first load through the final WFI frame.
`committed_counts` lists observed s3 after each accepted addition,
checked against a fresh signed count of the corresponding stream prefix.
`final_count` must still match at shutdown. These counts are private.
Only a complete stream publishes the byte 03. A failed retry has
`published: []` and `minus_fixed: null` because the work is incomplete.

Run `python3 -B cybersprite/smoke.py ThresholdChecks` for the sweep,
instruction breakdowns and trace controls. See the
[measurements](../EVIDENCE.md#rollback-costs-by-sample) for all 14 schedules.

## Replay one compact predicate

Run this host fixture from the repository root. No model is needed.

```sh
printf '%s' 'v1 i32->bool x<7' | python3 -B cybersprite/rv64/predicate.py
```

The local test spelling is 16 ASCII bytes without a newline. The exact
sibling serialization is unavailable here. This command accepts only
the literal prefix `v1 i32->bool x<` followed by canonical signed i32
decimal, with a maximum of ten digits and an optional minus for negative
values. The 26-byte limit is checked with one extra byte for overflow.
No flags, nesting, transport envelope, code, effects or policy fields.
Malformed or refused input exits 2 with empty stdout. An accepted input
prints one JSON report. Inspect `loads.off.fits` and `loads.on.fits`
separately. A refused configuration has empty `runs`.

1. [Threshold.lean](Threshold.lean) elaborates three Raw nodes at depth
   two with Int slot zero and a required Bool result. It wraps that term
   with 1 and 0 and compares its erasure with the independently pinned
   Mask for 7 before unary encoding. The submitted term compiles to six
   instructions and 39 bits. VM checks use three slots and fuel six.
   The local Lean process has a 30 second timeout. Host memory is unmeasured.
2. [predicate.py](predicate.py) checks both registers against the
   independent decoder on i32 extrema, −1, 6, 7 and 8. The local
   `rv64-count-lt7-predicate-v1` policy binds that source and the two
   blocks to a full synthetic ELF snapshot. Before replay, check the
   current policy, source, image including padding, aligned code ranges
   and both byte strings. Require fresh entry, dead a1, source fuel two
   and three reserved instructions per attempt including a possible retry.
3. Use the [split MCU map](#audit-flash-and-sram-separately). The 320-byte
   ELF reserves 144 flash bytes and 304 SRAM bytes including a 256-byte
   stack. The 32-byte monitor exceeds the 320-byte SRAM budget by 16.
   Both fixture traces are audited. Only the admitted load gets a replay.
   Peak RAM, a proved RAM bound and measured instruction totals are unknown.
4. Each independent run appends two repeats of the positive extreme to
   the six inputs. The trial starts with the pair and stages the single
   for seven calls. Two hits reuse the selection and execute again.
   The veto run flips the last private bit, retries the original input
   once with the pair and retains the previous selection. A failed retry
   aborts. Each trace commit contributes one bit to a private sum.
   Each successful run publishes the count three once.

The fixed single takes eight block instructions. Trial and veto take
nine and eleven. The existing MCU fixture assigns startup, dispatch,
checking, recovery, reuse, monitor and other charges. Its totals are
60, 66 and 72 respectively. These synthetic charges exclude host work.
No bootable caller, guest measurements, model costs, security proof or
adaptive advantage follows. Run `python3 -B cybersprite/smoke.py PredicateChecks`
for the focused controls.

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
Use the MCU profile below for split memory. Loader behavior and physical
fit remain open.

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

## Compare stack evidence under changing load

Run this offline example with the same local Lean build and Python 3.

```sh
python3 -B cybersprite/rv64/footprint.py --stack-sample | python3 -B cybersprite/rv64/footprint.py
```

The fixture uses the current Lean bytes in a synthetic 188-byte ELF.
All eight runs drain the same arrivals `[4,0,0,0,1,2,0,1]` and count three
alerts. With monitoring off, fixed and adaptive each change the highest
768 bytes of a 4096-byte buffer. The minimum sampled pointer reaches
1024 bytes deep on adaptive. The audit charges all 4112 physical bytes
including the guard. A 4224-byte budget leaves 80 bytes off and 32 on.
These values exercise the arithmetic only.

### Stack input for runtime

Use one UTF-8 JSON object up to 2 MiB, with exact keys as in the sample.
The same ELF, block checks, 256 KiB ELF limit, 30 second Lean timeout,
2–512 calls per run and failure behavior apply. The separate
`rv64-count-lt7-stack-v1` format keeps `elf`, `pair`, `single`, `budget`
and both `loads` modes. Set `unit` to `bytes`. Supply unsigned 64-bit
absolute addresses and half-open intervals from the same linker map.

- Top-level `stacks` lists 1–8 stacks shared across runs, at most 16384
  physical bytes combined. Each object describes a downward stack.
  Reserve `[start,end)`, guard `[start,low)` with at least four bytes,
  use `[low,top)` for the nonempty buffer and charge `[top,end)` for
  any excluded space such as alignment padding. Align `top` to 16 bytes.
- Each mode contains `runs` and `other`. Supply up to 64 additional
  nonempty `[start,end]` address pairs in `other`. Account for every
  writable zero-fill byte exactly once across stacks and other intervals.
  Each interval must lie wholly within one such ELF tail or start at or
  beyond the resident end. All intervals must be disjoint and fit in
  `[base,base+budget)`. This assumes contiguous writable external RAM.
  The reservation extends through the last load or reservation, whichever
  ends later. External alignment holes count too.
- Keep the four policies and their `calls`, `peak_ram` and `instructions`.
  Require all instruction records. Charge common guest instrumentation
  to `other` in the instruction record and additional monitor work to
  `monitor`. Include setup and shutdown in each total. Record any guest
  buffers in the RAM map. Keep `peak_ram` null if unknown.
- Replace each run's `stack_used` with `arrivals` and `snapshots`.
  Entry i of `arrivals` counts newly available samples just before call i.
  Start empty, add arrivals, then remove one per commit including a retried
  call. Require identical arrivals across runs, no underflow and no
  leftovers. `queue_peak` is the largest backlog just before removal.
  This checks aggregate work only. It cannot reconstruct task order,
  service delay or the phase that caused the deepest stack use.
- For each stack in map order, give one snapshot object with matching
  `start`, `before`, `after` and `min_sp`. Both strings cover `[start,top)`
  in increasing address order, two lowercase hex digits per byte.
  Initialize every guard byte to `a5` and every usable byte to `aa`
  before first use. Both snapshots must preserve the guard. Capture
  after the run before reuse. Supply the lowest sampled stack pointer,
  16-byte aligned from `low` through `top` inclusive, or null.

### Interpreting the comparison

`unchanged_prefix` counts contiguous fill bytes from `low`. The rest of the
usable buffer gives `fill_depth`, including holes above the lowest changed
byte. `sp_depth` is `top - min_sp`. Positive `sp_minus_fill` exposes depth
missed by the fill scan. Pointer samples can miss excursions too. Take the
larger available depth as `observed`. Compare `minus_fixed` and `minus_off`
in bytes inside each stack record and in total instructions at run level.
Use the same pointer sampling method for each comparison.

`remaining_usable` subtracts observed depth from usable capacity. It never
increases RAM available for admission. Fill-matching or restored bytes,
transient guard changes and unobserved pointer movement can escape both
checks. The audit assumes accurate map labels and observations. It supplies
no worst-case bound or evidence that the reservation can safely shrink.

## Audit flash and SRAM separately

Run from the repository root with the local Lean modules described above.

```sh
python3 -B cybersprite/rv64/mcu.py --sample | python3 -B cybersprite/rv64/mcu.py
```

This synthetic shared image needs 144 bytes of flash. Its 16 initialized
bytes also occupy SRAM. The 32 zeroed bytes hold 16 bytes each of reuse
and other state. One physical stack includes a 16-byte guard and 240
usable bytes. Monitoring reserves a further 32 bytes. At the sample
budget of 336 SRAM bytes both modes fit. Set `sram.budget` to 320 to
see the two decisions below.

| Mode | Flash bytes | SRAM bytes | SRAM remaining | Fits |
| --- | ---: | ---: | ---: | --- |
| off | 144 | 304 | 16 | yes |
| on | 144 | 336 | −16 | no |

The audit prints a report and exits 0 when both modes fit or 1 when
either exceeds a budget. Malformed evidence or placement outside physical
memory exits 2 with empty stdout. A mode's `fits` checks flash, SRAM
reservations and every supplied peak. Unknown peaks stay null. This
decision alone cannot establish that a board will run the image.

### MCU input for runtime

Use `rv64-count-lt7-mcu-v1` and `unit` set to `bytes`. Supply one UTF-8
JSON object with the sample's exact keys, at most 2 MiB. Keep the same
unsigned 64-bit addresses, lowercase hex ELF up to 256 KiB, 1–32 program
headers, executable block checks and 30 second Lean timeout. Use the
stack profile's 1–8 physical stacks totaling at most 16384 bytes,
snapshots, matched arrivals and 2–512 calls per run across all eight runs.

- Each of `flash` and `sram` gives a physical `base`, byte `size` and
  positive `budget` no larger than size. Regions must be disjoint.
  Charge each region from its base through the last occupied byte,
  including leading and internal placement holes.
- Use R or RX identity loads backed entirely by flash files. RW loads
  run in SRAM. Require at least one initialized RW load. For every
  file-backed load, `p_paddr` names its flash storage address in this
  specific linker contract. File intervals must be disjoint and so must
  flash storage intervals. Use eight-byte alignment for copy sources,
  SRAM load boundaries and the transition to zero-fill.
- Independently export `copies` as one `[flashSource,sramStart,byteCount]`
  per initialized RW load and `zeros` as one half-open `[start,end]` per
  nonempty RW zero-fill tail. Use increasing destination order and exclude
  empty operations. The audit compares the startup map with program
  headers. It cannot observe the startup code or authenticate the map.
- Supply one shared `reuse` interval and up to 62 shared `other` intervals.
  Each load has `runs` and `monitor`, null off and one extra interval on.
  Follow the stack profile's disjoint coverage rules. Each reservation
  lies in one zero-fill tail or beyond the final SRAM load. The zero-fill
  total describes bytes already covered by these labels or physical stacks.
  Sum `initialized`, `stack_reserved`, `reuse`, `other`, `monitor` and
  `gaps` for each SRAM reservation. Flash includes `flash_resident` (R and
  RX), `initialized` and `flash_gaps`.
- Record peak allocated SRAM including reservations, or null. For
  `instructions` use null if unmeasured. Otherwise add a positive
  `startup` charge for common cold initialization including copying and
  clearing. Exclude those instructions from `other`. Include dispatch,
  checking, recovery, reuse, monitoring and the rest through shutdown
  exactly once. Count the discarded single and retry in the body.
  Missing totals leave dependent differences null.

Use `python3 -B cybersprite/smoke.py MCUEvidenceChecks` for the focused
tests. No guest code is executed. The sample's instruction charges and
stack observations are synthetic. The budget excludes unreported hardware
reservations, flash erase granularity and any separate boot image.

## Audit two interleaved ROLL 8 jobs

From the repository root, use the same local Python and Lean build.

```sh
python3 -B cybersprite/rv64/rolling.py --sample | python3 -B cybersprite/rv64/rolling.py
```

The sample emits synthetic traces for a shared image. All ten runs publish
eight counts, four per job. A gives `[1,0,1,2]` and B gives `[1,1,0,1]`.
The trial spends 14 more assigned instructions than the cheaper fixed
policy in each comparison. The fixture reserves 144 flash bytes and
368 or 400 SRAM bytes with monitoring off or on. The zeros padding the
two real Lean blocks stand in for the rest of the image. No guest runs.

### Work and reservations

Use the sample's exact keys once each in one UTF-8 JSON document up to
2 MiB. Format `rv64-roll8-mcu-v1` reuses the [MCU](#mcu-input-for-runtime)
byte units, physical regions, copy and zero maps, 256 KiB ELF limit,
stack and monitor rules, 30 second Lean timeout and exit codes. Exit 0
means both modes fit, 1 reports a budget shortfall and 2 rejects input.

Start cold with A seeded by `[6,7,7,7,7,7,7,7]` and B by
`[7,6,7,7,7,7,7,7]`. The independent `work` record lists 1–31 more
rounds in order. Each round gives two arrays of signed i32 appends,
first A then B. Each job takes one or two values independently. Only
sevens are allowed in the first append round. Pin this record before
collecting traces. Publish after each job's turn, including both seeds.
Use the last eight samples of that job only. The oldest predicate
occupies bit zero. A slide removes that bit, shifts right and inserts
the next signed `x < 7` bit at bit seven, once per incoming sample.

Map three shared half-open SRAM intervals and up to 60 `other`
intervals. The reservation includes all padding and placement gaps.

| Interval | Minimum bytes | Start alignment | Contents |
| --- | ---: | ---: | --- |
| `reuse` | 8 | 2 | A then B, each with u16 end position (zero means unseeded), u8 history and u8 count |
| `stage` | 4 | 2 | One private successor in the same format, shared across serial turns |
| `windows` | 64 | 4 | Two independent eight-element i32 buffers for the pinned current windows |

The sample reserves 8 bytes for staging. The 256-byte stack remains
fully charged. Include all additional input queues, control state,
logging and recovery storage in the map. This profile assumes serial
turns and independent collection of the observation records.

### Run records

Each monitor mode supplies five runs. `full` recounts all eight values
without consulting a slot. `rolling` seeds by recount and always slides
thereafter. `trial` must slide on each first append and may then choose
either path per turn. A full trial recount also refreshes its slot.
The sample chooses one extra recount on A. The audit checks the recorded
choices and results, without prescribing a selection algorithm.

`rolling_swap` and `trial_swap` follow the corresponding policies with
one fault after both seeds. Exchange just the two history bytes before
the next A turn. For each job, stage the slide, veto the stale source
and recount that same current window privately. Only the recount may
publish. With two appended sevens both slides already give the right
successor byte and count. The prior byte still exposes the swap.

- Each run supplies `call` equal to `[single,false,2]` with the linked
  single address, dead a1 and original fuel 2 for every fresh entry.
  Each recorded predicate completes one compact instruction at adjusted
  fuel 1. The audit checks both ELF blocks against the local Lean probe.
- Give one record in `rows` per turn with `job` set to `A` or `B`,
  `before` equal to `[end,history,count]` or null for seeds and the
  fixed full policy, and boolean `veto`. End counts samples consumed
  by this job, starting at eight for the first completed window.
- `attempts` lists one private result or, on veto, both in order.
  Use `[kind,calls,history,count]` with kind `slide` or `full`.
  Record each completed call as `[x,a0]` in order. Include the incoming
  samples for a slide and the whole current window for a recount.
  Limit each run to 512 calls including discarded work and retries.
- `commit` lists every publication as `[job,end,kind,history,count]`.
  Exactly one must match the final attempt and an independent signed
  recount. Keep all rows identical between monitor modes for each policy.
- Supply the MCU `snapshots`, `peak_ram` and `instructions`. Charge
  positive startup, dispatch, check and other overhead including
  publication and shutdown. Charge reuse for every policy except
  `full`, recovery only with retries and monitor only when enabled.
  Charge all completed predicate instructions separately in `body`.
  The independent total must include all of these once. Use null for
  unavailable instruction records or peaks.

Differences subtract the named baseline from the run total.
`minus_rolling` uses the matching fault condition. `minus_best` uses
the cheaper of that fixed rolling run and the cache-free full run.
Missing totals propagate to dependent differences. These comparisons
assume complete, truthful observations and a common measurement interval.
They cannot establish execution, fault containment, scheduling fairness,
peak usage, savings on dedicated images or timing. Lean covers the
threshold block only. Run `python3 -B cybersprite/smoke.py RollingMCUChecks`
for the focused tests.

## Check per job retention and reset

Run from the repository root with the same prebuilt Lean modules.

```sh
python3 -B cybersprite/rv64/retention.py --sample | python3 -B cybersprite/rv64/retention.py
```

The [audit](retention.py) compares five policies on the same ten
invocations with monitoring off and on. The sample trial loses ten
assigned instructions to the best fixed policy in either mode.
This is an offline test of a proposed rule. Runtime compatibility,
guest execution, actual instruction totals and peak RAM remain open.

### Fixed workload and decision rule

Use format `rv64-roll8-retention-v1` and the sample's exact fields.
The audit pins the complete `work` array independently of the input.
Each invocation starts with the [two ROLL 8 seeds](#work-and-reservations)
and fresh windows, then takes two append rounds, A before B. Both
rounds use the same stride per job. Append sevens first. Then append
the corresponding prefix of `[-2147483648,7]` for A and
`[2147483647,-1]` for B.

| Invocation | A stride | B stride | Trial path for A then B | Event |
| --- | ---: | ---: | --- | --- |
| 1 | 1 | 2 | RR | Cold start |
| 2–4 | 1 | 2 | RF | Stale A history on 3 if A rolls |
| 5 | 2 | 1 | RF | First reversed input |
| 6–8 | 2 | 1 | FR | Retain reversed preferences |
| 9 | 1 | 2 | RR | Clear preferences before selection |
| 10 | 1 | 2 | RF | Replay the second input |

`F` recounts every window without a cache. `R` seeds by recount and
slides on both appends. Run all four fixed assignments `FF FR RF RR`
and `trial` separately from cold. The trial selects once per invocation
from two saved bytes in A,B order. Zero means cold. Zero or one
selects R and two selects F. After both jobs finish, store their last
append lengths. Fixed runs keep both bytes zero. On invocation 3,
replace rolling A's seed history with B's seed byte before A's first
slide, even if B uses F. Require a private retry and one publication.
A full recount has no cached history to corrupt.

### Trace and budgets

- Use the [MCU map](#mcu-input-for-runtime) and [rolling intervals](#work-and-reservations)
  plus `preferences`, a half-open reservation of at least two bytes
  starting on a two-byte boundary. Charge it throughout the session
  on the shared image. Allow at most 59 `other` intervals. Sample
  flash is 144 bytes. SRAM is 370 bytes off and 404 on, including
  two placement bytes before the 32-byte monitor. Keep physical stacks
  fully reserved. Report unknown peak allocated RAM as null.
- Use one UTF-8 JSON document up to 2 MiB, unique keys, ELF up to
  256 KiB, up to eight stacks totaling at most 16 KiB and one local
  Lean probe per process with a 30 second timeout. Each run has
  `call`, `peak_ram`, `snapshots` and ten `steps`. Each step has a
  consecutive `id` from one, `reset` (saved bytes immediately before
  clearing on 9, otherwise null), `before` (after any reset), `selected`,
  `after`, six [rows](#run-records) and `instructions`. Limit each
  run to 512 single calls across all steps, including retries.
- Set `basis` to `assigned` for synthetic costs or `reported` for
  supplied counters. Neither label authenticates a trace. This profile
  requires unsigned 64-bit costs throughout. Supply positive `dispatch`,
  `check` and `other` (including publication and any shutdown) on every
  step. Charge `startup` only on 1, `reset` only on 9 including fixed
  command handling, `selection` only for trial, `monitor` only when on,
  `reuse` only with slides and `recovery` only on retry. Each applicable
  charge must be positive and all others zero. Include the independently
  recounted predicate body exactly once in `total`. Give the running
  sum from cold in `cumulative`, including reset.
- Each trial step lists all `best_fixed` ties and `minus_best` against
  the lowest fixed cumulative cost over that same prefix. A negative
  difference favors trial. Exit 0 requires both modes to fit, 1 returns
  a shortfall report and 2 rejects the input without a report.
  Run `python3 -B cybersprite/smoke.py RollingMCUChecks RollingRetentionChecks`
  for the focused tests.
