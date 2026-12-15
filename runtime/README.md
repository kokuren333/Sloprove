# Sloprove OS experimental RV64 guest

Run from the repository root with the pinned Lean toolchain, Python 3,
clang-21 with RV64 support, ld.lld, llvm-objcopy, llvm-nm and QEMU virt
(qemu-system-riscv64, tested on 10.2.1). No root, guest firmware, model
or guest network required. The smoke test builds both temporary images,
checks the linked blocks and boots them.

```sh
python3 -B runtime/smoke.py
python3 -B runtime/smoke.py --console
```

## Compare rolling counts

This offline replay enables monitoring and rolling counts, compares two
fixed plans, corrupts a tentative result, changes strides, disables reuse,
fails a trial and restores the option.

```sh
printf 'a v1 COUNT_LT 7\n+c v1 ROLL 8\nCdfdidWpwXdwZUpwq' | python3 -B runtime/smoke.py --console
```

Stage with exactly `c v1 ROLL 8` (11 ASCII bytes followed by CR or LF).
`C` enables the option after checking the predicate and both 8→7 and
0→1 updates. `X` disables it, `U` undoes one change and `Z` injects
a failed activation trial. Each extension has its own volatile history.

Send **two adjacent keys** per comparison. The first selects the starts
of 16 eight-sample windows in each pinned 38-byte signed stream. Both
start at zero. The second selects the policy. All comparisons use fixed
quantum four, the releases and wait guard below, and the current monitor.
They leave the scheduler and rolling settings unchanged.

| First key | Stride between window starts |
| --- | --- |
| `d` | One on both streams |
| `g` | Two on both streams |
| `m` | One on A, two on B |
| `p` | A takes eight steps of one then seven of two. B takes eight of two then seven of one. |
| `t`, `u` | One except for steps of two at ordinals 4 and 12, or 3 and 4 respectively, counting from zero |

| Second key | Policy |
| --- | --- |
| `f` | Recompute every count with eight compact calls. |
| `a`, `b`, `i` | Always try rolling on A alone, B alone or both. Recompute elsewhere. |
| `w` | Use the current extension. Off recomputes all counts. |
| Uppercase second key | Same policy with a flipped low bit in A's eighth tentative count (H). |

Each job starts without a cached count. At adjacent starts, subtract
the departing alert bit and add the entering one with two fresh compact
calls. A gap requires a full count. The enabled extension suspends reuse
on that job after two consecutive gaps until the next group of eight
windows. Resume with a full seed. Cache data lasts one replay. Only
the checked count, including a successful reference retry, can seed the
next window. In the sample, `dW` reports `retried=H`, `commits=32` and
`low=12`. The decimal `slides=65534,65534` masks mark attempts on A and
B at ordinals 1–15, including H and the subsequent I. Disabled `dw`
reports `slides=0,0`. See [measured costs](EVIDENCE.md) before choosing
a policy. Fixed rolling won the six-profile mix.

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
two commits while the peer waits, whichever comes first. Recheck arrivals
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
| `+` | Enable the staged monitor after checking eligibility and probing 6 and 7. |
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

## Boundaries

The linker caps the image plus aligned BSS and a 4096-byte stack reservation
at 16384 bytes. QEMU uses one hart and 32 MiB RAM. No allocator, isolation,
persistent storage or reset recovery. The guest receives no model, keys
or code updates. Stack high water and physical MCU fit are unknown.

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
RV64 single-block executions to an accepted update. `rejected` and
`retry_once` cover the abstract cursor, position, count and credit.
Matching the C loop and its cache to that model remains empirical. The
smoke test checks every serial triple against the Lean fixture counts
and a separate Python schedule using per-window release times.

Boot counters cover job setup through the scheduling loop. UART `retired`
also includes command dispatch, parsing, checks through final assertions
and any retries. It excludes UART input waits and response formatting.
[Evidence](EVIDENCE.md) compares matching work under QEMU and charges
the extra staging and activation only to policies that use them.
