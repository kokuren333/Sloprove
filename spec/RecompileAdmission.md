# 2026-12-15 · Minimum v0 sums at runtime entry

**Question.** Does the one-push candidate minimize actual encoded bits
over *all* successful closed integer sum streams, and when can a hosted
caller accept it without hiding an intermediate limit failure?

**Hypothesis.** For fixed integer v the minimum is |v| + 6 bits. Every
other successful spelling costs at least ten more. Matching v and the
remaining fuel alone can still turn a monitored refusal into success.

## Evidence and choice

- [Neural-guided superoptimization in Ethereum](https://costa.fdi.ucm.es/papers/costa/AAGGHKR25.pdf#page=7)
  (2025), ComputeBounds, SearchOptimal and Definition 4. Checked the
  size-bounded SMT objective and the restriction to stack manipulation
  under uninterpreted arithmetic. Kept explicit bounds and a separate
  size objective. A predicted length cutoff could miss competitors here.
  Interpreting addition lets us use the triangle inequality instead.
- [End-to-End Verification of Stack-Space Bounds for C Programs](https://flint.cs.yale.edu/certikos/publications/veristack.pdf)
  (PLDI 2014), weights of behaviors and quantitative refinement. Checked
  the supremum over finite prefix weights. Adopted the all-prefix
  obligation. A call-frame byte metric cannot detect a large intermediate
  integer in a single VM slot. We check actual operand stacks using
  AxiomVM.step. Neither external implementation was run.

## Certificate and contract

For each integer v, competitors are complete v0 bitstreams containing
only pushInt and add. Starting empty, runEncoded must return integer v
for some stack bound, fuel and environment. The environment is unread.
Malformed encodings, traps, exhaustion and extra results cannot compete.

In Lean, `lift_success` reconstructs an IntSum from VM success and proves
exact reserialization. Decoder canonicality excludes alternate spellings.
For A additions the existing `lower_bits` gives |v| + 6 + 10A. With A = 0
the only tree is a literal. Thus **L = U = |v| + 6 bits, gap zero**.
The witness needs one slot and one step. `optimizeAll_minimum` proves the
existing sweep reaches it on every such successful execution, preserving
k spare steps by assigning k + 1 fuel. One pass and one proposal suffice.
No search horizon limits the lower bound.

`chooseSum` models a fresh Linux or Windows hosted invocation in pure
Lean. It independently decodes and replays the reference, rejecting any
operation outside the closed alphabet. `replay_sound` ties success to
actual exec at every instruction prefix, with a symmetric absolute-value
cap on every stack integer. The target must exactly match the canonical
literal and translated fuel. Selection requires fewer bits, permission
to replace and no observation of instruction timing. The environment
and stack limit stay fixed. The observable contract includes the monitored
result or refusal and the ordinary VM outcome. Peak values need only fit,
and no intermediate states are externally exposed.

`chooseSum_preserves` covers arbitrary proposals. Failure keeps reference
bits and fuel, including on a trap or insufficient budget. A monitored
caller still applies checkedSum to the selection and must respect refusal.
Fallback does not make an out-of-range reference safe to execute.
`chooseSum_optimizeAll` connects the successful permitted path to the
minimum. Validation itself takes work outside VM fuel. Host time, memory,
power and hardware area remain unbounded by these proofs.

## Experiment

Lean 4.36.0, from the repository root.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileAdmission AxiomProofs.Recompile
lake env lean -DwarningAsError=true tests/RecompileAdmission.lean
lake env lean -DwarningAsError=true --run tests/RecompileAdmission.lean
```

The compiled baseline `(5 + -8) + 1` took 40 bits and five steps.
Lifting recovered the source. The selected output matched the independent
bit string `00011110`, took eight bits and one step, and returned −2 with
three fuel units spare. Zero costs six bits and zero plus zero costs 16.
The alphabet matters. With multiplication, 6 × 6 takes 28 bits while
the literal 36 takes 42.

For a,b in 0…127, compile `(a + d) + (-d)` for both d = −b and d = b,
including both zero cases. With two slots and five steps, both ordinary
runs must give a and the emitted bits must spell the unary literal a.
At cap 127, only d = b with a + b > 127 should force fallback. All
32,768 cases matched, with 24,640 replacements and 8,128 refusals.
The source for (127 + 1) + −1 peaks at 128 after step three. Its minimum
passes alone at 127, but selection changes only when the cap reaches 128.
Further controls include bad fuel, missing permission, timing observation,
a sign flip, negative zero, trailing bits, stack overflow and a load.
These are bounded Lean replays against an arithmetic oracle. No host
speedup or independent engine result follows.

## Staged roadmap

1. **Wasm.** Carry IntSum into owned i32 modules. Check asymmetric signed
   limits at each node or prove a modular contract. Emit, lift and compare
   exact bytes and engine results against source evaluation. Reject malformed
   sections. Start a separate byte upper bound before seeking a lower bound.
2. **Runtime.** Before integration, bound decoder and replay work, model
   target capabilities and independently replay a minimal RV64 exit on an
   emulator. Require matching traps, resource boundaries and checkpoints
   before considering scheduling, cached versions or rollback. The entry
   proof gives no authority or certificate for a live transition.
3. **Neural.** Use two identical synthetic hidden units with rational output
   weights. Prove exact merging by distributivity, then seek a rounded
   counterexample and replay a representable scaled integer fixture through
   the shared IR. Count stored coefficients and operations separately.
   Weight-space edits, factorization and finite sampler rewrites need
   distinct functional, error or distribution contracts.
