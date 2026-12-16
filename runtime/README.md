# Sloprove OS experimental RV64 guest

For the separate [Wasm parser, checked data pass and pinned replay](WASM.md),
run `python3 -B runtime/smoke.py --wasm`. The default runtime suite also
runs these checks and requires Node.

Run from the repository root with the pinned Lean toolchain, Python 3,
clang-21 with RV64 support, ld.lld, llvm-objcopy, llvm-nm and QEMU virt
(qemu-system-riscv64, tested on 10.2.1). No root, guest firmware, model
or guest network required. The smoke test builds temporary images,
checks the linked blocks and boots them.

```sh
python3 -B runtime/smoke.py
python3 -B runtime/smoke.py --console
```

## Replay signed Max8 on the host and RV64

```sh
python3 -B runtime/smoke.py --max8
```

This offline diagnostic runs [one C replay](max8_replay.c) on the host,
then boots a test image twice with the linked COUNT_LT blocks. Use the
default monitor body. No stdin, custom stream, new console key or live
policy input. Each execution has a 12 second deadline. The image shares
the 16 KiB limit including 4 KiB of stack. Its test entry runs the signed
probe, the replay and then the ordinary small kernel through PASS.
The full smoke suite includes this check. To run only the host checks
with Clang, use `python3 -B runtime/max8_test.py`.

The combined command writes 96 newline-delimited `sloprove-bench-v1`
objects to stdout after success. Diagnostics go to stderr. Each target
has three variants. Each variant has four public fixtures and six
profiles each for `split=public` development
and `split=heldout-input-v1` evaluation. Group by target, split and
profile. Only QEMU trace rows have instruction measurements.
`minus_best_fixed_guest_instructions` subtracts the cheaper whole fixed
execution from `guest_instructions`. Add
`checked_replay_guest_instructions` to include a separate traversal with
the oracle and event counters. See [results and limits](EVIDENCE.md).

The `shared` fixture returns [8,8,5,9,8]. Both reversal fixtures start
with twelve i32 minima except for maxima at 4 and 8. Indices and steps
are zero-based. Apply the edit just before the indicated call.

| Profile | Starts | Edit | Expected rightmost positions |
| --- | --- | --- | --- |
| `reverse-repeat` | 0 1 2 1 1 2 3 4 | Step 4 sets position 8 to i32 min | 4 8 8 8 4 4 4 4 |
| `reverse-overlap` | 0 1 2 1 2 3 4 0 | Step 3 sets position 2 to i32 max | 4 8 8 8 8 8 8 4 |

The `boundary-recovery` fixture uses the [last twelve samples](coverage.json)
at absolute indices 8188 through 8199. Each slice starts at the listed
`origins` entry and ends just before 8200. Starts are
8188, 8189, 8190, 8191, 8192, **8193**, 8191, 8192, 8191.
Step 5 has only seven samples left. Require refusal with sentinel 42
unchanged and report null for its maximum and rightmost position.
Step 6 lowers position 8195 to i32 min, leaving the other i32 max
at 8193. Every accepted step must match a control that skips step 5.

On reversal and boundary rows, `rightmost` gives the fresh oracle positions.
`cached_winners` is null at each full bypass. `paths` gives each
observed scan, miss reason, hit or refusal. `next_cache` records the causal
flag after each step and stays false for both fixed strategies.
Python compares the input, slice bounds, output, path, history, flag and
each active winner and slot against the C record. C checks that every
input and active slot is an i32 extreme before encoding each array as
bits. Bit j is set for i32 max at offset or physical slot j.
Each boot must fit 8,192 bytes of UART output. All four fixtures
have empty metrics and stay outside the measurement intervals.

Each comparison trace starts at zero and takes 1,024 steps. Mixed runs alternate
strides +1 and +8 in blocks of 1, 8, 64 or 512 steps, starting with +1.
The [frozen split](coverage.json) uses a separate xorshift32 seed per
profile. Every fifth step that lands on a +1 transition edits a retained
sample before the call. Edits persist until the sample leaves. Stride
eight is a disjoint control. Input generation and edits are charged.
`inputs.edits_preserving_max` compares the current window immediately
before and after the edit. An expired winner takes precedence over
`events.changed`, which requires a surviving winner and unequal overlap.
Python pins the ordered starts and windows with SHA-256. The checked C
passes report a separate 32-bit input digest on both targets.

The [candidate](max8.h) accepts a contiguous stable slice at a zero-based
origin within 8,200 signed i32 samples. Callers supply valid disjoint
storage and reset between strategies. Each accepted start must have
eight available samples. Refusal preserves the output, cache and history.
The cache stores eight values by absolute index modulo eight. Reuse
requires the previous rightmost maximum to survive and every retained
value to match. Otherwise replace the snapshot with a fresh scan.
Version 1 of the causal selector starts with two full scans, then tries
the cache only after a completed stride of +1. Leaving cached mode
discards eligibility. Returning starts cold. All three options are
test fixtures outside the Lean proof and runtime admission policy.

## Replay the checked monitor offline

Run one cold boot with a fixed operator script and automatic reply checks.
The first command uses the deterministic default. The second exercises
the same path with a literal example of optional development-side data.

```sh
python3 -B runtime/smoke.py --replay
SLOPROVE_POLICY='COUNT_LT 7' python3 -B runtime/smoke.py --replay
```

The body is at most 32 ASCII bytes with no line ending. Only the exact
body `COUNT_LT 7` passes. A different threshold stops the build before
boot. The launcher removes the variable from its child environment and
passes the body as one argument to Lean. The operator owns the v1 stage
line and all following keys. `--replay` ignores stdin and limits the
QEMU run to 12 seconds. `--console` gives the local operator UART control.
Never connect a model to that input. The equivalent manual replay is

```sh
printf 'a v1 COUNT_LT 7\n+-a v1 COUNT_LT 6\n!rrfq' | python3 -B runtime/smoke.py --console
```

After enable and disable, both the wrong stage line and failed trial
must leave `active=0 staged=1 undo=1`. The first `r` restores monitoring.
The next is refused with `active=1 staged=1 undo=0`. The fixed compact
run must report 12 low-credit events, 32 commits and checksum 4320.
Both refusals are deliberate guest tests in the trusted script.

For every body accepted by `approveText`, `approved_monitor` proves
that AxiomLang infers the six-node conditional with one integer input
to the pinned mask source. It also binds the emitted pair to the
existing fuel-two rewrite. This covers one fixed expansion. A general
compact source parser and model evaluation are outside this replay.

Before boot the launcher resolves `original` and `compact` in the
temporary ELF. It checks each aligned block plus its four-byte return
at the named address in both the flat image and the executable load
segment. The link layout starts at `0x80000000` and uses identical
physical and virtual addresses. The full smoke suite also swaps the
labels and separately corrupts the compact return in a copy. Neither
fixture boots. UART access can select linked options only. There is no
guest update mechanism.

### Who controls each input

| Source | Authority in this example |
| --- | --- |
| Optional development proposal | One bounded body for `Emit.lean`. A refusal ends that invocation before guest compilation or boot. No automatic retry with the default. |
| Local operator | `--console` accepts UART keys. `--replay` supplies its own eight commands and quit. Both select volatile settings from the same linked image. |
| Trusted build | The local sources, intent, Lean dependencies, compiler, linker and launcher determine the executable and its checks. Only a separate trusted rebuild can change the linked options. |

The full smoke command runs [a test observer](replay_test.py) in fresh
Python processes. It checks direct child arguments and proposal variable
removal, and compares SHA-256 of the temporary ELF at QEMU launch.
The default, explicit body and explicit body with operator keys on stdin
must give identical replay output. The same keys through `--console`
insert one extra `f` after the failed trial, before restore. That run
must report zero events with 32 commits and checksum 4320. All other
guest replies must match. A wrong cutoff and a body with a newline and
keys must reach only the Lean emitter and fail there.

The observer runs only in the test. It cannot establish who supplied
stdin, validate descendants of the tools or prevent file changes after
inspection. Keep the build environment and terminal under local control.
The body is the existing fixed monitor shorthand. The guest never parses
model output or accepts a host plan, ELF or proof as a command.

### Check the linked calls

Both images run a cold probe before any timed workload. Look for
`probe pair=4 single=4` and a separate retired instruction count.
Before enabling the monitor, including undo to on, the guest repeats
the probe and charges it to that command. Each form gets seven fresh
calls on success, with inputs −2147483648, −1, 0, 6, 7, 8 and 2147483647.
[The wrappers](probe.S) check sign extension of each incoming C `int`
and return both full registers. Each a0 must equal the bit for x ≤ 6.
The pair must change a1 from 101 to 7. The single must preserve −103.
Boot halts on failure. A failed monitor trial returns before changing
the active or undo slot.

The full smoke command also builds a test console with an incorrect
upper word in the expected scratch value on re-enable. It checks refusal,
zero events while disabled, a single successful restore and 12 events
afterward. No proposal or console key can set that expectation.

`probe_registers` proves the two individual block outcomes for the
specified sentinels and all signed i32 inputs. The diagnostic observes
a1 and is excluded from replacement. Production still assumes dead a1.
The local toolchain, unchanged build files, loader, C calls, argument
extension, assembly control flow and QEMU remain outside the proof.

## Learn a rolling policy across invocations

This offline example stages the monitor and ROLL 8, trains on mixed
strides, tries changing work, then disables, fails a trial and restores.

```sh
printf 'a v1 COUNT_LT 7\n+c v1 ROLL 8\nCmypYgzdygyXZUgyq' | python3 -B runtime/smoke.py --console
```

Use two adjacent ASCII keys per replay. The first chooses a pinned
profile and the second selects the policy. Learning requires active
ROLL 8 and accepts every rolling profile except the in-run lifecycle
test `l`. Each invocation starts with two empty caches. The guest retains
one volatile preference byte per job across learning invocations.

| Command | Expected observation |
| --- | --- |
| `my` | Try two-stride reuse on both jobs. Record `excess=0,15`. |
| `pY` | Reuse on A alone. Expect `slides=510,0 doubles=65024,0`, one H retry and `excess=7,8`. |
| `gz` | Reuse on both again. Recover P once, with `low=12 commits=32` and `excess=15,15`. |
| `dy` | Recompute both in full. Learn `excess=0,0` even while bypassing reuse. |
| `gy` | Reuse on both and record `excess=15,15`. |
| `XZUgy` | Clear preferences, preserve undo on the failed trial and restore cold. Both jobs seed afresh and report `doubles=65534,65534`, `undo=0`. |

Each job has 15 positive strides starting from position zero. A step
of one, two or three adds zero, one or two to its score. After both
jobs finish, the guest obtains the sum from the last accepted start
minus 15 using the immutable profile. The score is in 0–15. At the
next `y`, a score through 11 selects fixed two-stride count reuse on
that job. Higher scores select full recomputation. Zero is the cold
default. Only `y` and its fault variants teach. A successful change of
rolling activation clears both scores, including during `l6`.

The [measured comparison](EVIDENCE.md) charges the learner for its
own setup and `XZU`. It lost on four equal phases. It finished ahead
on the longer doubles workload. The choice lags a phase change by
one replay and treats jumps and uniform doubles with equal span alike.

## Change ROLL 8 while both jobs are running

Try the ordered predicate cache with an error that preserves the count.

```sh
printf 'a v1 COUNT_LT 7\n+c v1 ROLL 8\nClsUl9l8l4l0q' | python3 -B runtime/smoke.py --console
```

`ls` runs adaptive byte reuse with a stale copy of A's second window.
Before computing C it swaps bits 5 and 7, changing 127 to 223. Both
have seven set bits. After the shift, 111 and the expected 63 each
have six. The order check catches the mismatch. Expect `retried=C`,
`low=12 commits=32` and `undo=0`. The next `U` is refused. The other
four replays corrupt P under adaptive bytes, fixed bytes, fixed
two-stride recount of departures and full recomputation respectively.
All four report `retried=P`. The [measurements](EVIDENCE.md) favor
fixed `e` over either byte policy for this workload.

This offline example stages and enables the monitor and rolling option.
It runs a changing-stride workload with a final-credit error, tries a
second undo, then runs the fixed two-stride control with the same error.

```sh
printf 'a v1 COUNT_LT 7\n+c v1 ROLL 8\nCl6Ul4q' | python3 -B runtime/smoke.py --console
```

`l6`, `l9` and `ls` use the two pinned streams below and a predetermined sequence.
There is no UART read during a replay. The first 12 publications leave
A at ordinal 8 and B at 4. B yields the last two slots of its grant
when new work arrives. The next two dispatches each last two windows.

| After publication | Action at dispatch end | Next work |
| ---: | --- | --- |
| 12 | Disable and clear both caches | A computes I and J in full without caching. |
| 14 | Fail the activation trial and preserve undo | B computes e and f in full without caching. |
| 16 | Recheck and restore the option, consuming undo | A seeds at K and B at g. Each can reuse only after its own seed. |

Expect `slides=254,65024 doubles=63488,398`, `retried=P`, `low=12`,
`commits=32` and `undo=0`. The following `U` is refused. The `X12`,
`Z14` and `U16` counters measure the three actions inside `retired`.
`l4` makes the same yield with no extension changes and reports zeros
for all three. Use `p4` for the uninterrupted fixed control. Fixed
two-stride reuse won both [comparisons](EVIDENCE.md).

## Compare rolling counts

This offline replay enables monitoring and rolling counts, compares full
and fixed rolling plans, corrupts the last A count, disables reuse, fails
a trial, restores the option and exercises suspension on larger jumps.

```sh
printf 'a v1 COUNT_LT 7\n+c v1 ROLL 8\nCgfgigeg6XgrZUg6jrq' | python3 -B runtime/smoke.py --console
```

Stage with exactly `c v1 ROLL 8` (11 ASCII bytes followed by CR or LF).
`C` enables the option after checking the predicate, the 8→7,
0→1, 8→6 and 0→2 updates and byte shifts 255→127→191.
`X` disables it, `U` undoes one change and `Z` injects
a failed activation trial. Each extension has its own volatile history.

Send **two adjacent keys** per comparison. The first selects the starts
of 16 eight-sample windows in each pinned 38-byte signed stream. Both
start at zero. The second selects the policy. All comparisons use fixed
quantum four, the releases and wait guard below, and the current monitor.
Only the adaptive `l` replay changes rolling history. Scheduler settings
are preserved throughout.

| First key | Stride between window starts |
| --- | --- |
| `d` | One on both streams |
| `g` | Two on both streams |
| `m` | One on A, two on B |
| `p` | A takes eight steps of one then seven of two. B takes eight of two then seven of one. |
| `l` | Same starts as `p` with a yield at 12. Adaptive modes require active ROLL 8 and perform the three actions above. |
| `t`, `u` | One except for steps of two at ordinals 4 and 12, or 3 and 4 respectively, counting from zero |
| `j` | A takes four steps of three, four of one and seven of two. B reverses this sequence. |

| Second key | Policy |
| --- | --- |
| `f` | Recompute every count with eight compact calls. |
| `a`, `b`, `i` | Fixed stride-one reuse on A alone, B alone or both. Recompute elsewhere. |
| `e` | Fixed stride-one and stride-two reuse on both jobs. |
| `o`, `v` | As for `e` on A alone or B alone respectively. Recompute elsewhere. |
| `y` | Use the previous per-job scores as described above. Requires active ROLL 8. Refused on `l`. |
| `k` | Fixed stride-one and stride-two reuse with one predicate byte per job. |
| `w`, `r` | Use the enabled extension on both jobs with stride one only or both strides respectively. Off recomputes all counts. |
| `n` | Same as `r` with the predicate bytes. |
| `s` | Only in `ls` with active ROLL 8. Inject the stale byte described above. |
| Uppercase of `f a b i e o v y k w r n` | Same policy with a flipped low bit in A's eighth tentative count (H). |
| `0` through `6` | Select `f a b i e w r` respectively and flip the low bit at A's final credit (P). |
| `8`, `9` | Select `k` or `n` with the P error. `7` stays invalid. |
| `x`, `h`, `z` | Select `o`, `v`, `y` respectively with the P error. These aliases are lowercase only. |

Each job starts without a cached count. In the count-only plans, subtract
the departing alert bit and add the entering one with two fresh compact
calls at adjacent starts. At stride two, `e`, `o`, `v`, enabled `r` and
the jobs selected for reuse by `y` remove two
bits and add two using four fresh calls.

In `k` and enabled `n`, bit zero is the oldest result. Subtract it,
shift right and insert the new compact result at bit seven, twice for
stride two. For each tracked window the guest independently sums and
packs all eight direct comparisons. A wrong count or byte requires a
private eight-call pair retry. After checking the count, store the byte
from the accepted samples. Disable clears both bytes. Each job has
five bytes of cache state, including a separate validity and position
field because zero can represent a valid window.

Unsupported strides require a full count. After
two consecutive misses on a job, `w`, `r` and `n` suspend reuse until its
next group of eight windows. Resume with a full seed. Cache data lasts
one replay. Only the checked count, including a successful reference
retry, can seed the next window.

Decimal masks `slides` and `doubles` mark stride-one and stride-two
attempts on A and B, with bit zero for the first ordinal. In the sample,
`g6` reports `doubles=65534,65534`, `retried=P`, `commits=32` and
`low=12` before disable and after restore. Disabled `gr` reports both
masks zero. In `jr`, A reseeds at ordinal 8 and rolls at 9–15. See
[measured costs](EVIDENCE.md). Fixed `e` won the six-profile mix.
Full recomputation still won on uniform stride two.

### Check refusal when the retry also fails

Run the ordinary fixed two-stride control from the repository root.

```sh
printf 'a v1 COUNT_LT 7\n+c v1 ROLL 8\nCg4q' | python3 -B runtime/smoke.py --console
```

The two exact v1 stage lines take 15 and 11 ASCII bytes before LF.
After enabling both options, `g4` runs 16 windows of width eight per job
at stride two and fixed quantum four. A's last window P changes from six
to seven in private. The eight original calls recover six. Expect
`retries=1 retried=P low=12 commits=32` and then `bye`.

To train first and then change strides, use the same two stage lines.

```sh
printf 'a v1 COUNT_LT 7\n+c v1 ROLL 8\nCmypzq' | python3 -B runtime/smoke.py --console
```

`my` finishes with scores `0,15`. On `pz` only A reuses counts.
P changes from three to two, the retry recovers three, and both jobs
finish. Expect `excess=7,8`, one retry at P, 12 events and 32 commits.

`python3 -B runtime/smoke.py` checks each script on three cold boots.
Only the middle image has `TEST_BAD_RETRY`. It omits the help menu to
fit the same 16384-byte reservation and flips bit one of the retry sum.
Only the trusted build can include this fixture. The suite expects the
ordinary final count check to halt this image with `FAIL` before quit.
Each scripted boot has a 12 second timeout.

Read `retry P 1 6 7 6 4 6` as one retry, the tentative count before
and after corruption, the same pair for the retry, then the independent
count. `commits 27 7` gives publications and low-credit events. Each
`job` lists cursor, previous start plus one, count, resume, gap, bits,
slides and doubles. A retains one credit and B retains four.

The suite checks all 27 records through O and the 16 untouched bytes
after them. For `g4` the tail is cold zeros displayed as dots. For
`pz` expect `retry P 1 3 2 3 1 3` and `excess 0 15`. The last five
triples still belong to `my`, followed by a zero. Only the prefix
counts toward this replay. A third boot repeats the ordinary control
from empty state. There is no persistent recovery or in-place resume.
The [fixed comparison](EVIDENCE.md) charges setup and the same P fault
to each two-replay sequence. Fixed `me` then `p4` won this comparison.

### Check B's last credit after A finishes

Run `python3 -B runtime/smoke.py` from the repository root. Only the
suite builds with `TEST_FAULT_B`. It moves the fault to B for the
scripted `my pz` and fixed `me p4` comparisons. Use the case of
`retried=p` in the result to identify B. The menu describes the ordinary
console, where the same keys still target A. Neither a proposal nor a
UART command can choose the test build.

The first B image retries once and publishes `0p6` at slot 32. Learning
then reports `excess=7,8`. With `TEST_BAD_RETRY` added, look for
`retry p 1 6 7 6 4 6 commits 31 11` followed by `excess 0 15` for
learning or `excess 0 0` for fixed. The 31 committed triples include
A's final `0P3` and end at B's `0o6`. The remaining `0p3` and NUL
belong to the previous run. B still has one credit. Both double faults
must exit 1 before quit. The suite repeats each successful one-retry
run from cold and checks clean `my py` and `me pe` controls.

## Replay changing queue depths

This local example enables monitoring and scheduling, runs normal and vetoed work,
disables the scheduler, fails a trial, restores it and compares fixed four.

```sh
printf 'a v1 COUNT_LT 7\n+s v1 FAIR 2\nEwWDTRw4q' | python3 -B runtime/smoke.py --console
```

| UART input | Effect |
| --- | --- |
| `s v1 FAIR 2` then CR or LF | Stage the single scheduler option. Exactly 11 ASCII bytes before the delimiter. |
| `E`, `D`, `R` | Enable, disable, or undo one change. Activation probes peer depths 0 through 16 and the threshold boundary. |
| `T` | Try enabling with a deliberately wrong quantum at peer depth one. Retain both active setting and undo point. |
| `w` | Replay with the current scheduler. Off means fixed quantum one. |
| `1`, `2`, `4` | Replay with that fixed quantum, preserving scheduler settings. |
| `W`, `J`, `K`, `L` | As for `w`, `1`, `2`, `4` respectively, with one veto at A's final credit. |

The scheduler and monitor have independent volatile slots. Status fields
refer to the extension addressed by the command. The monitor also observes
queue runs. Only the three exact add lines can stage an option. The guest
accepts no uploaded code, input stream or free-form policy.

Each run starts two FIFO streams A and B with 16 credits each. The input
uses the first 23 signed bytes of each stream. Window i covers samples i
through i+7. Publish the count of samples at most six, in order per job.
Each fresh call uses the linked compact predicate. Check each tentative
count against a direct sum. On veto or mismatch, discard it and retry
once with the linked pair before publication. An incorrect retry halts.
Only the accepted window consumes credit or contributes a monitor event.

| Prior global publications | Newly ready A | Newly ready B |
| ---: | ---: | ---: |
| 0 | 8 | 0 |
| 5 | 0 | 4 |
| 12 | 8 | 8 |
| 28 | 0 | 4 |

Start with A. Prefer the peer at each dispatch if ready. Adaptive grants
four windows when alone, one when the peer has a single window left and
two otherwise. Every policy ends a dispatch at budget, empty queue or
two commits while the peer waits, whichever comes first. Profile `l`
also yields at publication 12. Recheck arrivals
after each publication, including inside a four-window dispatch. A gap
counts intervening publications while continuously ready. It excludes
private retries and makes no elapsed-time guarantee.

Read `trace` in triples. The first digit starts a dispatch of 1, 2 or 4,
or 0 continues it. A–P and a–p identify the window in A and B respectively.
The last digit gives the count. For example `4A80B7` starts a grant of
four with counts eight and seven. `gap` reports the maximum wait and
`at_limit` counts waits of two. In the example `W` reports `retried=P`,
32 commits and 12 low-credit events. Reverting restores the prior trace.

## Try the scheduler monitor

In the console, type `a v1 COUNT_LT 7` and press Enter. Then type
`h+h-h!hrfvq` one key at a time without Enter. The six runs report
`low=0, 12, 0, 0, 12, 12`. Each run commits 32 batches with checksum 4320.
For a noninteractive replay including a cold reference run and a refusal, use

```sh
printf 'ba v1 COUNT_LT 7\nh+h-h!hrfa v1 COUNT_LT 6\nvq' | python3 -B runtime/smoke.py --console
```

| UART input | Effect |
| --- | --- |
| `a v1 COUNT_LT 7` then CR or LF | Stage the only approved monitor. Leave active state and undo history unchanged. |
| `+` | Check eligibility, both register traces and the compact 6 and 7 boundary before enabling. |
| `-` | Disable monitoring. Keep the staged option for reuse. |
| `r` | Restore the previous on/off setting once. Recheck before restoring on. |
| `!` | Try enabling with an injected bad probe. Preserve active state and undo history. |
| `b`, `h`, `f` | Run reference, adaptive after two turns per job, or fixed compact from entry. |
| `v`, `V` | Run adaptive or fixed compact with one late batch veto and reference retry. |
| `q` | Terminate QEMU. |

The monitor add line is exactly 15 ASCII bytes before CR or LF. After `a`, `s` or `c` the
console waits for the delimiter even on mismatch. It discards malformed
tails in constant space with bounded work per byte. Only the accepted
ID survives. Single keys are local operator controls. Never pipe model
output into the console. Missing stages, redundant changes and empty
undo requests are refused. Responses show `active`, `staged` and whether
`undo` is available. All three slots start empty on each cold boot.

Two cooperative jobs each get 16 turns of 256 signed samples from −128
through 127. Each run resets jobs and counts. The monitor counts turns
entered with six or fewer credits left per job. It reads pre-commit credit
only after accepting the batch. A veto discards the tentative sum and
restores the affected job's reference plan. It leaves the independently
selected monitor in place. The veto targets job zero at one remaining
credit when monitored and eleven otherwise.

An optional host proposer can supply the policy body via `SLOPROVE_POLICY`
(up to 32 ASCII bytes, only `COUNT_LT 7` accepted). The independent intent
is x ≤ 6. The build refuses `COUNT_LT 6` before boot. The optional host-only
experiment `python3 -B runtime/hint.py LOCAL_MODEL.gguf` requires
llama-completion on PATH. It benchmarks hints only.

## Observe stack use during replay

Run `python3 -B runtime/smoke.py` with QEMU 10.2.1. Look for fourteen
`stack` lines. Each identifies the last line of operator keys or the
small image, QEMU exit code, minimum observed stack pointer, depth and
remaining stack in bytes, total linked reservation, observed adjustments
and duplicate samples. Exit 1 is required on all four double failures.
`--console` and `--replay` keep their ordinary QEMU invocation.

The [test observer](stack_test.py) reruns selected cold boots from the
same ELF. It compares all UART bytes and exit status with the checked
ordinary boot. Each replay has a 12 s deadline, at most 128 input and
8192 output bytes on UART, and a 4 MiB streamed debug limit. No trace
file, extra guest command or guest storage is needed.

For this uncompressed RV64IM Zicsr build, the observer checks the two
startup instructions that set `sp` and samples the next PC at `stack_top`.
It scans executable words for writes to x2 and expects only
`addi sp,sp,imm` after startup. It requests QEMU registers before each
such adjustment, at its successor and at the final store before the halt
loop. A missing successor, unexpected delta, misalignment or value outside
the inclusive `bss_end` to `stack_top` interval fails the test. See the
[measurements](EVIDENCE.md) for the separate fixed and adaptive costs.

## Boundaries

The linker caps the image plus aligned BSS and a 4096-byte stack reservation
at 16384 bytes. QEMU uses one hart and 32 MiB RAM. No allocator, isolation,
persistent storage or reset recovery. The guest receives no model, keys
or code updates. Observed stack depth covers the selected paths only.
The test assumes unchanged linked code, ordinary aligned control flow
and complete QEMU logs at the selected PCs. It cannot detect every
missing frame, memory access outside a frame or stack corruption.
Worst-case stack requirements and physical MCU fit remain unknown.

Emit.lean imports the existing Sloprove RV64 proof. The approved theorem
covers signed i32 inputs in the block semantics at fresh entry with dead
a1 and a two-word reference budget. low_credit relates the specification
to the intended predicate. Neither proves the C scheduler, monitor lifecycle,
UART, counter, assembler, linker, emulator, model, hardware or full OS correct.

[Schedule.lean](Schedule.lean) proves ordered counts and one credit per
publication for complete per-job executions in its abstract model. Its
two-job guard preserves the wait bound for arbitrary preferences from a
valid state. Given seven shared samples and an exact previous count,
`slide_exact` bounds the arithmetic and `slide_blocks` relates two fresh
RV64 single-block executions to an accepted update. `slideTwo_exact`
and `slideTwo_blocks` cover six shared samples and four fresh calls.
`reseed_slideTwo` starts from an arbitrary stale count and a full sum.
`rejected`, `retry_once` and `last_mismatch` cover the abstract cursor,
position, count and credit, including a final low-bit error.
`change_cacheOK` and `publish_cacheOK` preserve exact seeded counts
for immutable per-job windows given a valid initial state and available
credit. The model assumes staging and takes trial outcomes as inputs.
`disable_clears`, `off_preserved` and `restore_after_failure` cover both
seeds and undo. `fresh_seed` relates cold proposals and committed counts
to sums of fresh RV64 block executions on signed bytes.
`packed_spec` bounds the ordered encoding and relates its population
to intent. `push_exact`, `push_block` and `push_two_blocks` cover
the shift arithmetic and fresh incoming calls given exact overlap.
`change_byteOK` and `publish_byteOK` extend the two-job model with
the ordered bytes. `stale_retry` covers a byte veto at equal count.
`stride_excess` and `learned_last` relate the final recovered position
to the bounded per-job score for 15 positive strides spanning at most
30 from zero. `scores_reset` covers disable, failed activation and
restore. `learned_checked` proves one intended publication with credit
for any preference and optional candidate. `learned_retry` equates
retry to fault injection when that candidate, if present, is exact.
`final_retry_scores` covers a missed final A offer with an arbitrary
retry value. In the abstract completion rule a second mismatch preserves
A and both previous scores. A correct retry commits A, but the pending
scores take effect only if B has also finished.
`final_b_retry_scores` covers A complete and B at 15 after a missed
offer. A second miss keeps B unchanged, one credit and both old scores
at 31 total commits. An exact retry completes B and takes both new
scores. The proof assumes the starting cursors and supplied scores.
Matching the C loop and its cache to that model remains empirical. The
smoke test checks every serial triple against the Lean fixture counts
and a separate Python schedule using per-window release times.

Boot counters cover job setup through the scheduling loop. UART `retired`
also includes command dispatch, parsing, checks through final assertions
and any retries. It excludes UART input waits and response formatting.
[Evidence](EVIDENCE.md) compares matching work under QEMU and charges
the extra staging and activation only to policies that use them.
