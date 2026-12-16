# Signed Max8 · 2026-12-16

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

## Contract and evidence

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

## Resource contract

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

## Reproduce

Lean 4.36.0 targeted checks passed on 2026-12-16. The final command
emits one fixture record. The supervisor's uncached gate is pending.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileMax8
lake env lean -DwarningAsError=true src/AxiomLang/RecompileMax8.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileMax8.lean
lake env lean -DwarningAsError=true tests/RecompileMax8.lean
lake env lean -DwarningAsError=true --run tests/RecompileMax8.lean
```

Next prove state validity and independent fallback admission across
changing strides. Freeze policies before held-out evaluation. Compare
with both fixed plans including lookup, invalidation, switching and
failed attempts. A single target lowering needs separate verification.
