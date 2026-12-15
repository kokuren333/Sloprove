# A poll allowance for compact RV64 replay

2026-12-15 · Can one caller-owned allowance bound empty and data polls
together while preserving signed alert counts across a refused frame?
For nine single-byte reads of `1:i32:x<7`, predict acceptance with three
empty reads, refusal with four in any positions, then two alerts with
exactly one rollback after a fresh boundary.

## Design evidence checked 2026-12-15

- [Zephyr Kernel Timing, timeout loop](https://docs.zephyrproject.org/latest/kernel/services/timing/clocks.html)
  computes an end time once with `sys_timepoint_calc` and derives the
  remaining timeout inside the loop. Recomputing a relative deadline
  there moves the origin. Fix the allowance when the frame opens.
- [FreeRTOS V10.0.0 §2.6, pp. 33–34](https://www.freertos.org/media/2018/FreeRTOS_Reference_Manual_V10.0.0.pdf#page=33)
  initializes timeout state before the UART loop. `xTaskCheckForTimeOut`
  adjusts the remaining wait across wakeups and handles tick overflow.
  Carry a decreasing count here. Neither clock API bounds the number of
  immediate polls, and our event proof gives no elapsed-time guarantee.
- [Arduino AVR Stream.cpp, lines 26–33 and 185–190](https://raw.githubusercontent.com/arduino/ArduinoCore-avr/master/cores/arduino/Stream.cpp)
  calls `timedRead` for each byte and restarts its timer per call. Reject
  per-byte renewal for this contract. Four empty polls interleaved with
  nine bytes can meet every individual wait limit yet exceed twelve polls.

## Offline contract

Use `Recompile.RV64.Predicate.beginFrame` and the current selector. Submit
each chunk to `poll`, including empty chunks. The twelfth poll leaves
zero credit and still permits `retire`. A thirteenth event expires the
frame before inspecting its payload, even after a complete valid prefix.
Stop requesting data at expiry. The caller discards any remaining suffix
and signals retirement independently. Only `retire` can return reports.
Thread both returned states forward. Immediate repeated retirement
returns no reports. A new copy of an entire valid frame is a new request.

`polls_foldl` and `polls_append` connect individual events and split
submissions to the bounded offline driver. `polls_exact` and
`polls_inspected` give the remaining credit and the saturated byte count
over the first twelve polls. `polls_limit` requires only a thirteen-event
prefix including the excess event. `poll_accepted_iff` preserves the
[exact admission conditions](RecompileRV64Predicate.md).
`poll_replay_sound` inherits actual RV64 recompilation, ordered results
and the signed count. `run_frames_exact` equates the final selector and
every optional report list with length-guarded concatenated replay for
any finite history. The specification alone needs whole-frame lengths.

Keep one selector, a phase, credit in 0..12 and at most nine payload
bytes until retirement. The tenth byte causes overflow. The offline
history retains inputs and outputs for inspection. The live interface
needs no history. Caller obligations include serialized state ownership,
fresh calls, authentic boundaries, bounding input allocation, draining
discarded data and preventing redelivery of old states. An unbounded
source can still impose unbounded external discard work. No scheduling
deadline, physical RAM bound, guest implementation, OS isolation or
post-effect retry guarantee follows.

## Reproduction

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Poll
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Poll.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Poll.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Poll.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Poll.lean
~~~

Lean 4.36.0 passed all 220 placements of three empty polls and refused
all 715 placements of four. Eleven further controls covered empty input,
long suffixes, overflow, truncation, wrong threshold, live scratch,
low fuel and malformed source or offer. All 726 refusals kept the hot
selector. Each next valid batch vetoed reuse once, returned masks
`[1,1,0,0]` for `[-8,6,7,8]` and finished hot.

Reuse the [framing prices](RecompileRV64Frame.md). Charge all submitted
polls, inspected bytes and retirement at one each, preflight at twelve
when pending and unexpired, refusal at one. Use identical admission for
both policies. Execution charges setup 4, word 10, dispatch 2, validation
8, reuse 2 and recovery 5. Fixed compact uses the prevalidated single or
the valid pair on veto. With all empty polls first, the offline history
gave these illustrative totals.

| Frame | Polls | Bytes inspected | Admission | Adaptive | Fixed compact |
|---|---:|---:|---:|---:|---:|
| Cold clean | 12 | 9 | 34 | 108 | 86 |
| Expired | 13 | 8 | 23 | 23 | 23 |
| Hot, first veto | 12 | 9 | 34 | 123 | 101 |
| Total | 37 | 26 | 91 | 254 | 210 |

A trailing thirteenth empty poll instead costs 24 on refusal. Adaptive
loses 44 units over the displayed history. `poll_break_even` cancels
common admission only against pair body charges. No measured speed,
energy, token, model, total image or RAM result. Both block bodies still
occupy twelve bytes together.

For runtime and product, replay the displayed sequence and trailing
empty control in isolated guest COUNT_LT 7. Compare actual discard work,
publication, instruction counts, image and peak RAM against fixed compact.
Report the Lean evidence separately from any guest measurements.
