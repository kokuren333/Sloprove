# Replay eight sample alert windows offline

From the repository root, use installed Lean 4.36.0 and Python 3.8+ with
writable `product/` for disposable imports. This example uses synthetic
stdin. It requires no model, guest, installation or network.

```sh
printf '%s\n' 'os1:00000004:COUNT_LT:7:ROLL:8' | python3 -B product/os/app.py roll 00000004 7 6,6,7,7,7,7,7,7,7,7,6,6 0,2,4 0add,0enable,3revert --proposal
```

Expect `selected.counts` of **2, 0, 2**. The first window seeds the
count with eight predicate calls. Each update uses four. Append
`--veto 2` to discard the update at start 4 and retry on the original
pair. Expect three publications, four attempts, two stores and exit 1.
Remove the pipe and
`--proposal` for deterministic compact recounts. Run
`python3 -B product/smoke.py` for the [fixture and crossover](os1.json)
under `roll`, including all veto positions.

## Local contract

`app.py roll GEN 7 CSV STARTS CONTROLS [--proposal] [--veto INDEX]`

The operator pins every argument. Count signed values strictly below 7
over the eight samples beginning at each requested start. The profile
fixes the width even without a proposal.

- GEN is eight lowercase hex digits. Change it for new requirements,
  inputs or builds. There is no authentication or retained history.
- CSV contains 8–64 canonical signed i32 decimal samples in at most 767
  ASCII bytes. No spaces, plus signs, leading zeros or negative zero.
- STARTS is `all` or a strictly increasing list of 1–57 comma-separated
  zero-based starts in 0 through sample count minus 8, at most 160 bytes.
  Use canonical decimals. Only full windows are available. The difference
  between two successive starts determines the stride. The proposal has
  no stride field.
- CONTROLS uses the [FAIR lifecycle](FAIR.md#inputs-and-authority) with
  one tick per published **window**. Use `-` or up to eight actions in
  at most 79 bytes. At each tick through the final publication count,
  apply actions in listed order before the next attempt. Start empty,
  `add` to stage, `enable` to activate, `disable` to stage again, and
  `revert` from either occupied state to empty. End empty. A valid
  proposal alone never activates the slot. Ignore controls on refusal
  or absence after validating the pins.
- Only `--proposal` reads stdin. Supply a finite ASCII record
  `os1:GEN:COUNT_LT:7:ROLL:8` with optional final LF and EOF. The reader
  allows 33 bytes and reads byte 34 to detect overflow. An open stream
  can block. Never treat model output as arguments or code.
- INDEX is the zero-based **request ordinal**, independent of the start
  offset. A veto discards the tentative result and saved state, clears
  the slot, cancels further controls and retries that request privately
  by direct recount on the original pair. Continue with that fallback.
  One veto applies at the same ordinal to every comparison row.

Exit 0 gives the eligible replay plan or the compact DIRECT default.
Exit 1 gives a refused offer with that default, or a rollback with DIRECT
on the original pair. Earlier proposal errors take precedence in `reason`.
`matched` records admission before veto, null for no offer. The plan
describes an option for replay. The trace records what actually ran.
On invalid pins, missing reference or inconsistent counts expect exit 2
and no plan. Discard incomplete output. A guest must recheck its own
requirements and linked options. No transport or deployment is provided.

## Execution and costs

[Stream.lean](Stream.lean) round-trips the candidate Mask through VM
encoding, compares the typed threshold and checks the ROLL width. It
uses `Recompile.RV64.recompile` at fuel 2 with dead a1 and executes both
blocks on each sign-extended sample. Lean sums the original bits for
every full window. The host independently checks both traces and these
sums against the pinned inputs. Only the [fresh block contract](README.md#scope-and-trust)
has the referenced proof in this tree. Neither matching the intended
requirement to a user's needs nor the replay and costs are proved.

[Replay](roll.py) compares every tentative value with its Lean reference
before publication. Each trace row records the first attempt. Its
`calls` field counts modeled predicate evaluations for that attempt,
excluding the independent check. A separate `retry` identifies an
eight-call replacement. Only a surviving seed or update can save a
start and count. Every control invalidates this pair.

With the slot active and saved start `p`, reuse for a new start `s`
only when `s - p` is 1 or 2. Subtract the bits at positions in
`[p, s)` and add those in `[p + 8, s + 8)`. A stride of two retains
six contributions. On a miss, including any larger gap, recount all
eight. Save that seed only if the next pinned start is one or two
positions ahead. No online arrival prediction is tested.

For each block the fixed policies are `direct` (always recount),
`rolling` (adjacent starts only) and `stride2` (strides one and two).
Both reuse policies seed unconditionally on misses. The two `stride2`
rows follow the original four. Fixed rows avoid offer and control costs.
They face the same work, reference checks and veto. `best_fixed`
uses hindsight with the first minimum winning ties. `delta_units` is
selected minus best fixed. Eligibility carries no performance guarantee.

Charge one unit for admission, optional offer check, each lifecycle
action, dispatch, attempt lookup, lookahead, cache probe, saved pair,
sample load, modeled block instruction, add or subtract, result check,
recovery, commit and yield. Charge eight extra original-pair evaluations
with loads and additions per attempt for independent checking, including
retry. The host precomputes and reuses traces. These equal weights model
a possible guest implementation. They exclude host compilation, replay
of alternatives, serialization and diagnostics.

Without veto, fixed compact `stride2` minus fixed compact `direct` costs
`2 * windows - 18 * adjacent_pairs - 12 * stride_two_pairs`. Omit the
last term for `rolling`. A probe and store cost two per window. Reuse
saves six or four evaluations, each with a load, instruction and
arithmetic operation. The stride comparison is included in the probe
or lookahead. [Results](../EVIDENCE.md) include both crossovers and
losses. They depend on these weights.

Per trial, at most 57 publications, 58 attempts and 1,856 modeled block
instructions including checks. One reusable pair holds a start in 0–56
and count in 0–8, plus validity or a sentinel. Both blocks occupy 12
bytes total. Packed inputs need at most 256 sample bytes and 57 start
bytes. These are payload bounds. Python also holds two bit traces, up to
57 reference counts and seven trial histories, repeating the best row in
JSON. No persistent cache, guest RAM, image size or timing result.
