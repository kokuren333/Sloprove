# Signed Max8 · 2026-12-16

## Rightmost winner and expiration · 2026-12-16

**Public max8-v1 returned [8, 8, 5, 9, 8] at starts [0, 1, 3, 11, 12].**
On the baseline's `edges` stream the first two samples are both INT32_MAX.
At starts 0 and 1 the winning absolute index is 1. The transition uses
one read and six VM fuel. At start 2 that winner expires. With 41 fuel
the request returns nothing and clears state. A full grant of 42 fuel
and eight reads returns −1 at index 8, including after a cold retry.
No retry runs automatically.

- **Compiler** can use [appendVM and scan](../src/AxiomLang/RecompileMax8Winner.lean)
  with [append_exact, serial_equiv and fallback_vm](../proofs/AxiomProofs/RecompileMax8Winner.lean).
  Each join runs the existing encoded AxiomLang direct gate via
  `Select.joinVM_exact`. A single serial traversal carries the index.
  Erasing it yields the value of `runVM serial 3 42 2` by `runVM_exact`.
  Running the original replay and then rescanning for the index would
  require additional reads.
- **Runtime** can import `AxiomProofs.RecompileMax8Winner`, start with
  `Recompile.Max8.Winner.replace xs` and retain only the result of
  `AxiomProofs.Recompile.Max8.Winner.advance cache start grant`.
  Publish `next.map Entry.point` in the Winner namespace. Use a new
  empty cache on stream replacement. The type assumes immutable input
  and certified state. It does not validate mutable memory or RV64
  cache bytes. See [controls](../tests/RecompileMax8Winner.lean) and
  [theorem names and limits](Recompile.json).
- **Product and marketing** can report exact signed values, tie indices
  and refusal behavior for this Lean contract. These public controls
  establish no native equivalence, timing, held-out result or benchmark
  score. Keep fixed serial and the conservative selector available.

### Tie policy and proof

Checked both primary references independently on 2026-12-16 before coding.

- [Bottleneck 1.3.7 move_argmax](https://bottleneck.readthedocs.io/en/stable/bottleneck.move.html#bottleneck.move.move_argmax)
  resolves ties toward the right and numbers positions backward from
  the newest sample. Its distance zero means absolute index `start + 7`.
  Use absolute Nat indices here so a surviving index stays unchanged.
  Its floating output and missing-value conventions do not apply.
- [Rust Iterator::max_by_key](https://doc.rust-lang.org/std/iter/trait.Iterator.html#method.max_by_key)
  retains the last item with a maximal key and gives no item on empty
  input. Traversing in increasing index order therefore selects the
  incoming sample when its value equals the VM result. The iterator
  contract alone allows short nonempty inputs. Max8 requires all eight.

`scan_exact` seeds from the first real sample. `Rightmost` proves window
membership, attainment, an upper bound and strict inequality for every
later sample. On a valid adjacent request `expires_iff` characterizes
loss of the last maximum in the seven shared samples. `survivor` extends
that overlap with just the incoming sample. Always reusing on outgoing
equality would keep INT32_MAX at start 2. Keeping the leftmost tie would
lose the reuse at start 1. `conservative_reuse` proves inclusion of the
old reuse decisions for corresponding certified entries, before grants.

`invalidated` covers repeats, gaps and backward moves. `step_exact`,
`preserved` and `cleared` apply per request with changing grants.
`trace_exact` covers any start list under the uniform full grant,
including invalid ranges and subsequent cold recovery. The old selector
below remains unchanged and intentionally expires on outgoing equality.

### Logical resource grants

| Admitted path | Reads | VM joins | Fuel | VM stack slots | Live operands | Host value equalities | Cache entries |
|---|---:|---:|---:|---:|---:|---:|---:|
| Reuse | 1 | 1 | 6 | 3 | 2 | 1 | 1 |
| Fresh or expired | 8 | 7 | 42 | 3 | 2 | 7 | 1 |

`route_fits`, `admission_iff`, `reuse_iff` and `fallback_iff` give the
grant checks. Invalid or underfunded paths read no samples and run no
gates. Each call uses the shared 30-bit gate with two environment slots.
The value model replaces the old maximum with the VM result while
retaining the incoming operand for one equality. The index is separate
metadata. One logical entry holds two Nat indices and one signed value,
one more index than the conservative baseline. Proof fields erase.
Count the range and grant checks separately from value comparisons.
A valid request looks up the cache, compares starts if populated and
checks index survival only if adjacent. Replace or clear state once per
request. No physical allocation, host stack, dispatch or time bound.

### Reproducible controls

The [new test](../tests/RecompileMax8Winner.lean) enumerates all 1,024
length-ten arrays over the two signed i32 extremes. Each starts cold
and requests 0, 1 and 2. A backward search from the right edge checks
indices independently against the reference maximum. Both selectors
agree on all 3,072 values. Of 2,048 transitions the conservative selector
reuses 1,016 and the indexed selector 2,040. Counting one gate per reuse
and seven otherwise gives 92,448 versus 55,584 VM fuel. The indexed
selector also performs 9,264 host value equalities and 2,048 index
survival checks. The conservative selector uses 2,048 outgoing sample
comparisons. This alphabet favors ties.

The six public stride panels use the same 1,025 requests per row,
input and switch definition as the baseline below. Every value also
matches both fixed VM replays. No window has duplicate values here.
Routes, switches and fuel match the conservative rows exactly. Indexed
selection removes one probe per adjacent request. For stride 8 the
fixed serial scan uses the same reads and fuel without index tracking.

| Strides | Reuses | Expirations | Switches | Reads | Host value equalities | VM fuel |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 964 | 60 | 121 | 1452 | 1391 | 8346 |
| 8 | 0 | 0 | 0 | 8200 | 7175 | 43050 |
| Alternating | 482 | 30 | 964 | 4826 | 4283 | 25698 |
| Blocks of 8 | 482 | 30 | 174 | 4826 | 4283 | 25698 |
| Blocks of 64 | 482 | 30 | 76 | 4826 | 4283 | 25698 |
| Blocks of 512 | 482 | 30 | 62 | 4826 | 4283 | 25698 |

These are logical charges per selector on Lean 4.36.0 and AxiomVM v0.
Diagnostic route inspection, test oracles and separate baseline runs
are excluded. No end-to-end advantage follows.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileMax8Winner
lake env lean -DwarningAsError=true src/AxiomLang/RecompileMax8Winner.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileMax8Winner.lean
lake env lean -DwarningAsError=true tests/RecompileMax8Winner.lean
lake env lean -DwarningAsError=true --run tests/RecompileMax8Winner.lean
lake env lean -DwarningAsError=true --run tests/RecompileMax8Select.lean
```

Targeted checks passed on 2026-12-16. Supervisor uncached verification
remains pending. Next check the emitted signed joins on one fixed target.

## Online selection and handoff · 2026-12-16

**The checked selector returns [8, 8, 5, 9, 8] on public max8-v1.**
With starts `[0,1,2,3,11,12,13]` the result is `[8,8,8,5,9,8,none]`.
The unique 8 leaves at start 3. With 41 fuel the selector clears its
cache and publishes nothing there. With 42 fuel and the full read and
storage grants it publishes 5. No evidence here justifies replacing
a fixed implementation for performance.

- **Compiler** can use [choose, step and joinVM](../src/AxiomLang/RecompileMax8Select.lean).
  [survivor, joinVM_exact and step_exact](../proofs/AxiomProofs/RecompileMax8Select.lean)
  connect adjacent reuse to `referenceAt` through the same typed Pool
  gate and encoded AxiomVM as the fixed plans below. Serial fallback
  uses `runVM_exact`. The host selector has no native lowering proof.
- **Runtime** can import `AxiomProofs.RecompileMax8Select`, initialize
  with `Recompile.Max8.Select.replace xs` and use
  `AxiomProofs.Recompile.Max8.Select.advance cache start budget` once per
  request. Retain the returned cache and publish `next.map Entry.value`.
  See [executable controls](../tests/RecompileMax8Select.lean) and the
  [coverage index](Recompile.json). Never keep an old entry on refusal.
- **Product and marketing** can report exact signed answers or explicit
  refusal under the Lean contract. Switch counts below illustrate why
  equal VM fuel leaves end-to-end cost unresolved. There is no timing,
  machine-code equivalence, held-out result or external benchmark score.

### Evidence and decision

Independently checked both sources on 2026-12-16 before implementation.

- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  requires exact recovery of the state after removing a row. An inverse
  that returns null requests recomputation. Its floating-point example
  loses a unit. Here the loss would be forgetting the runner-up when
  the old maximum leaves. Refuse reuse on equality, even for ties.
- [SQLite window functions §5](https://www.sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  removes 4, inserts 8, then observes 16 in the sum example. Its value
  callback leaves state available for the next request. Check the outgoing
  sample before combining the incoming one. Keep observation separate
  from candidate selection. Subtraction cannot undo a maximum.

A cache entry stores one previous start and one exact signed maximum.
Its proof field requires `referenceAt xs start = some value` for that
immutable array. Replacement initializes an empty cache. A host that
mutates or deserializes state needs a separate validity check. Only a
one-step advance can reuse. A strictly smaller outgoing sample leaves
the maximum among the seven shared samples, so one signed VM join with
the new last sample suffices. Repeating the cached 8 unconditionally
fails at start 3. A multiplicity counter alone would still lose the
runner-up when the last copy leaves.

`invalidated` proves cold behavior for repeated starts, gaps and backward
moves. `admission_iff` and `fallback_iff` characterize publication.
`preserved`, `cleared` and `publication` relate the returned state to
the current request even with changing grants. `trace_exact` covers every
list of starts with a uniform sufficient grant, including invalid ranges
and recovery on subsequent requests. Each decision sees only the current
start, grant, previous entry and applicable samples.

### Per-request contract

| Successful route | Probe reads | Input reads | VM calls | VM fuel | VM stack slots | Live operands |
|---|---:|---:|---:|---:|---:|---:|
| Fresh serial | 0 | 8 | 7 | 42 | 3 | 2 |
| Adjacent reuse | 1 | 1 | 1 | 6 | 3 | 2 |
| Expiration then serial | 1 | 8 | 7 | 42 | 3 | 2 |

`Budget` fields in order are sample reads, VM stack slots, VM fuel and
logical live operands. Each fresh gate uses the same 30 bits and two
environment slots described below. `route_fits` and `bounded` cover the
declared model. Invalid ranges and zero read grants take no samples.
An adjacent probe consumes one read even on denial. Only the chosen
route runs after its full budget check. With eight reads an expiration
can therefore refuse where a fixed serial scan succeeds. There is no
retry or transfer of a reuse grant to serial. A uniform `⟨9,3,42,2⟩`
suffices. Persistent state, host work and the stream are separate from
the two logical operands.

### Public synthetic controls

Each row starts cold at 0, then takes 1,024 strides on 8,200 signed
samples `xs[i] = (i mod 17) − 8`. Mixed rows repeat a block of stride 1
then an equally long block of stride 8. The test compares every output
with `referenceAt` and the two fixed VM plans. Both fixed plans cost
8,200 reads and 43,050 VM fuel per row, with their respective live limits.
These are deterministic model counts for Lean 4.36.0 and AxiomVM v0.
They exclude the extra diagnostic probe and reference runs in the test.

| Strides | Reuses | Expirations | Algorithm switches | Reads | VM fuel |
|---|---:|---:|---:|---:|---:|
| 1 | 964 | 60 | 121 | 2476 | 8346 |
| 8 | 0 | 0 | 0 | 8200 | 43050 |
| Alternating | 482 | 30 | 964 | 5338 | 25698 |
| Blocks of 8 | 482 | 30 | 174 | 5338 | 25698 |
| Blocks of 64 | 482 | 30 | 76 | 5338 | 25698 |
| Blocks of 512 | 482 | 30 | 62 | 5338 | 25698 |

For each row count 1,025 cache lookups and writes, 1,024 adjacency
checks, one host signed comparison per reuse or expiration, and one
invalidation per gap or expiration (1,024 minus reuses). Switches count
changes between serial and reuse after the first result. Stride 8 saves
no reads or fuel and still requires cache management. Alternation and
512-step blocks differ by 902 switches at equal reads and fuel. Keep
these charges separate until target costs for checks, switching, state
and dispatch are available. This is an online rule independent of the
offline frontier below. No tuning or holdout evaluation took place.

### Reproduce selection

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileMax8Select
lake env lean -DwarningAsError=true src/AxiomLang/RecompileMax8Select.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileMax8Select.lean
lake env lean -DwarningAsError=true tests/RecompileMax8Select.lean
lake env lean -DwarningAsError=true --run tests/RecompileMax8Select.lean
```

Targeted checks passed on 2026-12-16. The last command emits one public
fixture record. Supervisor uncached verification remains pending.

## Fixed reductions and replay

The public `max8-v1` fixture returned **[8, 8, 5, 9, 8]** at starts
`[0, 1, 3, 11, 12]`. All 13 complete windows agreed across the serial
and balanced reductions and both VM replays. Start 13 was refused.
This is a fixture. There is no timing result or held-out score.

- **Compiler** can use [Recompile.Max8](../src/AxiomLang/RecompileMax8.lean)
  with [balanced_eq_reference and checked_maximum](../proofs/AxiomProofs/RecompileMax8.lean).
  Use `referenceAt` for full recomputation and `checked` for pairwise reduction.
- **Runtime** can replay `runVM pairs 3 42 4 xs start` or the fixed
  `runVM serial 3 42 2 xs start`. See `fits_iff`, `runVM_exact` and
  [executable controls](../tests/RecompileMax8.lean). A refusal returns
  `none` and authorizes no fallback.
- **Product and marketing** can report a proved signed result and a
  depth versus storage tradeoff. No single compiled eight-input program,
  native code correspondence, adaptive win or throughput claim follows.

### Contract and evidence

Input is an immutable array of signed Int32 values and a zero-based Nat
start. Require start + 8 ≤ size using mathematical arithmetic. Return the
maximum as an exact Int. `checked_maximum` supplies a witness in the
requested window and an upper bound for every member. `rejected_iff`
covers all other ranges. No padding, retained state or future samples.
External parsers must check representability before conversion.

Primary sources checked on 2026-12-16 before implementation.

- The [Lean fixed-precision integer reference](https://lean-lang.org/doc/reference/latest/Basic-Types/Fixed-Precision-Integers/)
  specifies signed value preservation for Int32.toInt and wrapping on
  overflow for Int32.ofInt. Widen every leaf before comparison. A zero
  initializer would give the wrong result for all-negative windows.
- The [C++ working draft §26.10.2](https://eel.is/c%2B%2Bdraft/numeric.ops#numerics.defns)
  recursively splits a sequence into two contiguous subsequences. Keep
  that order, change the grouping and prove the specific reassociation
  with Int.max_assoc. This rule supplies no execution speed estimate.
- The [Python itertools sliding_window recipe](https://docs.python.org/3.14/library/itertools.html#itertools-recipes)
  primes seven elements at width eight and emits only after another
  append. Independently checked all 13 complete frames by zipping eight
  shifted suffixes. The recipe does not check arbitrary requests.

Retaining only the last maximum loses the runner-up. The unique 8 at
start 2 expires at start 3, whose maximum is 5. A plan repeating offset 6
instead of 7 passes start 0 but gives 5 at start 4 where 9 is required.
Reject it structurally even on the passing window. Further tests cover
empty and seven-item arrays, a large start, both signed extremes, every
unique maximum position, tied maxima and expiration of both copies.

### Resource contract

| Fixed plan | Logical sample reads | Max operations | Dependency depth | Peak live values | VM fuel |
|---|---:|---:|---:|---:|---:|
| serial | 8 | 7 | 7 | 2 | 42 |
| pairs | 8 | 7 | 3 | 4 | 42 |

`resources` counts tree leaves and joins. Depth counts dependent joins.
Peak counts a left-first traversal retaining one left result during the
right traversal, replacing two inputs in place. These are separate
models. The replay runs sequentially. Invalid ranges read no samples.

Each successful replay makes seven fresh calls to the same 30-bit v0
[direct gate](RecompilePool.md), two integer environment slots, empty
stack, three stack slots and six fuel per call. The host checks aggregate
fuel before replay. Unused budget stays unassigned. The existing
`AxiomProofs.Recompile.Pool` theorems `eval_source`, `compile_source`,
`execute`, `bits_size` and `run_bits` connect typed AxiomLang and the
encoded VM. `replay_eq_eval` composes calls in Lean. Host checks, array
access, tree traversal, environments, decoding, dispatch and allocation
are outside VM fuel. No bound on physical RAM, wall time or code bytes.

For finite local plans, `offlineCost` checks ordered offsets, slots,
fuel and live value limit before comparing depth and peak. `chosen`
and `covered` reuse [Pareto](RecompilePareto.md) for feasible selection
and strict coverage of discarded feasible plans. At limit 8, serial and
both tied pairs survive. The right-skewed (7, 8) loses to serial (7, 2).
The cheaper single read fails validation. Limit 2 leaves serial alone,
limit 1 leaves none. The frontier is relative to the offers. Input order
is an optional offline preference. This check grants no deployment rights.

### Reproduce fixed plans

Lean 4.36.0 targeted checks passed on 2026-12-16. The final command
emits one fixture record. The supervisor's uncached gate is pending.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileMax8
lake env lean -DwarningAsError=true src/AxiomLang/RecompileMax8.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileMax8.lean
lake env lean -DwarningAsError=true tests/RecompileMax8.lean
lake env lean -DwarningAsError=true --run tests/RecompileMax8.lean
```

Next verify the compiler lane’s emitted signed joins against the typed
gate on one fixed target. Freeze the policy and cost definitions before
comparing complete costs against the best feasible fixed plan on separate
held-out inputs, programs and targets. Include refusals and failed attempts.
