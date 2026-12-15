# Bounded input for compact RV64 predicate replay

2026-12-15 · Can the caller split an untrusted proposal anywhere without
changing publication or carrying stale bytes into the next call? Predict
two alerts for all 256 partitions of `1:i32:x<7` on `[-8,6,7,8]`, zero
reports for each corrupted frame and two alerts again after a veto.

## Primary evidence checked 2026-12-15

- [Zephyr 4.2.0 ring_buf_get_claim and ring_buf_get_finish, lines 342–391](https://raw.githubusercontent.com/zephyrproject-rtos/zephyr/v4.2.0/include/zephyr/sys/ring_buffer.h)
  document short contiguous claims at wrap and separate accounting for
  consumed bytes. The [current API](https://docs.zephyrproject.org/latest/doxygen/html/group__ring__buffer__apis.html)
  also separates a possibly short wrapped read via `ring_buf_get_ptr`
  from `ring_buf_consume`. A short read cannot signal the end of a
  proposal. Assume one serialized reader.
- [FreeRTOS V10.0.0 reference manual §9.6, pp. 385–386](https://www.freertos.org/media/2018/FreeRTOS_Reference_Manual_V10.0.0.pdf#page=385)
  leaves an oversized message pending and returns zero for an undersized
  destination. Retrying a nine-byte read could block the next proposal.
  Require the caller to retire the entire failed frame. Resetting a pure
  receiver cannot itself clear a transport queue.
- [Netty 4.2 DelimiterBasedFrameDecoder, lines 287–300 and 319–334](https://netty.io/4.2/xref/io/netty/handler/codec/DelimiterBasedFrameDecoder.html)
  keeps discarding an oversized frame even when it reports failure early.
  Retain overflow until a separate end event. Avoid delimiter scanning
  and a running excess length. Accepting at byte nine would publish
  before a subsequent NUL could invalidate the proposal.

## Interface and guarantees

In `Recompile.RV64.Predicate`, start with `reset`. Pass each data chunk to
`feed`. Only the independent caller invokes `finish receiver selector qs`
at the frame boundary, takes the returned reset receiver and selector,
and publishes the optional batch once. `framedReplay selector chunks qs`
models exactly one complete frame offline. The proposal supplies only
bytes. Host v1 plans remain separate. Keep the existing [predicate,
VM and RV64 contract](RecompileRV64Predicate.md) including fresh calls,
dead a1, exact fuel, fail-closed preflight and pre-execution veto.

`Receiver.pending` carries a proof of at most nine retained payload bytes
in reverse order. The tenth transition discards them. `feed_bound` gives
the saturated byte count, including that transition. `feed_append` and
`receive_eq` cover arbitrary finite splits, including empty chunks.
`receive_limit` shows the first ten nonempty chunks suffice from reset.
Only the proof flattens the input. `finish_iff` pins bytes and every call.
`framed_replay_eq` gives the entire direct replay result and a reset on
both paths. `overflow_preserves` and `framed_refused` preserve the incumbent
with no reports. `framed_replay_sound` combines `accepted_recompile` and
`replay_sound` for the exact pair, single, ordered masks and signed count.

The caller must supply authentic boundaries, retire discarded suffixes,
bound input allocation and empty polls, and prevent duplicate delivery.
An endless sequence of empty polls has no byte progress. The logical cap
excludes list cells, length checks, reversal, input storage, VM working
space and allocator peaks. No transport implementation, guest parser,
concurrent publication, post-effect retry or OS security proof.

## Reproduction and results

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Frame
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Frame.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Frame.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Frame.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Frame.lean
~~~

All passed with Lean 4.36.0. Each of eight gaps was cut or joined.
All 256 distinct partitions reproduced the full cold trace and fixed
compact observations `[1,1,0,0]`. For each partition append NUL, change
7 to 8, end before 7, or append 1,024 bytes followed by another valid
proposal in the same frame. All 1,024 refusals retained the hot selector.
Each returned receiver then accepted a valid frame with a first-call
veto, rolled back once and finished hot with count two. Separate guards
cover empty polls, empty frames, live scratch, short fuel, malformed
original and wrong offer. The earlier failure came from a reserved
proof token used as a function name. Renamed it to `checkIntent`. The
token scan and [direct block replay](RecompileRV64Predicate.md) passed
again with 24 QEMU register pairs. Framing ran only in Lean.

### Illustrative work units

Charge one per submitted chunk even on early discard, one per byte
transition and one for finish/reset. Assign 12 for a non-overflow
preflight and one for refusal. These are scenario prices, independent
of the eight inference steps. For the four mutations above the full
refusal charges are c + 13, c + 23, c + 22 and c + 14 respectively,
where c counts the original partition before any appended chunks.
Add the next batch separately.

Use the [same execution prices](RecompileRV64Predicate.md) for both
policies, including setup 4 and dispatch 2 per call. Fixed compact uses
a prevalidated single or the valid pair on veto, with recovery 5.
Adaptive also pays for validation and reuse. Both pay c + 22 for a
valid frame including preflight.

| Four calls | Adaptive words | Fixed words | Adaptive total | Fixed total |
|---|---:|---:|---:|---:|
| Cold clean | 5 | 4 | c + 96 | c + 74 |
| Hot, veto first | 6 | 5 | c + 111 | c + 89 |

`framed_break_even` cancels only common receive and preflight charges
against the original pair body baseline. The clean adaptive margin
against that baseline is six units before any extra work. Adaptive
loses by 22 units to fixed compact in both trials. No measured timing,
token savings, model run, energy, total image or RAM result. The two
block bodies still occupy twelve bytes together.

For product and runtime, replay the same boundary and veto sequence in
the offline guest. Check discarded suffix handling, observed registers,
instruction counts, image and peak memory against fixed compact. Report
the guest evidence separately from this Lean result.
