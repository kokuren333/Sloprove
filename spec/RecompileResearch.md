# Recompilation research

## 2026-12-15 · Typed sum prefixes with a fuel-sensitive continuation

**Question.** Can a decoder recover a nested closed integer sum from a
caller-selected instruction prefix and fold it while preserving all outcomes
of an arbitrary suffix, even if the suffix lacks fuel?

**Hypothesis.** For a sum with A additions, the original prefix uses
2A + 1 instructions. If its stack peak and fuel fit, replacing it by one
push and reducing the input fuel by 2A leaves the suffix exactly the same
stack and fuel. Reusing the original budget can change the outcome.

### Public evidence checked

- [Decompilation into Logic — Improved](https://www.cl.cam.ac.uk/~mom22/decompilation/fmcad12.pdf)
  (2012), sections II–III. The example pairs an extracted function with a
  machine-state certificate and conditions. Adopted the separation between
  recovering a computation and proving its effect. This straight-line
  fragment needs no control-flow reconstruction. Its observable fuel requires
  a precise step count beyond reachability in some number of steps.
- [Isabelle HOL Isar examples](https://isabelle.in.tum.de/library/HOL/HOL-Isar_Examples/document.pdf#page=13),
  sections 3.3–3.4. Checked the arbitrary-stack execution lemma and binary
  compilation order. Retained induction generalized over the initial stack.
  The example emits the right operand first and uses a total list machine.
  AxiomVM emits the left first, checks stack growth and can trap. The right
  subtree therefore runs with one extra occupied slot.
- [Secure Optimizations on Ethereum Bytecode Jump-Free Sequences](https://cris.bgu.ac.il/en/publications/secure-optimizations-on-ethereum-bytecode-jump-free-sequences-2/)
  (2025), abstract. The competing strategy validates individual optimized
  sequences in Coq, including superoptimizer output. Here the fixed grammar
  permits one proof for all successful lifts. No EVM equivalence result or
  assumption about exhaustion is imported.
- [Harnessing heap analysis for the synthesis of superoptimized bytecode](https://costa.fdi.ucm.es/papers/costa/AlbertCGRR25.pdf)
  (2025), objective-function discussion around Fig. 2. Checked the distinction
  between instruction count and other static costs. We count VM steps and
  encoded bits separately. Unary literal magnitudes make bit cost depend on
  operands. No solver or heap model is needed for this rule.

### Design and result

`Recompile.optimizePrefix n maxStack fuel bits` decodes the entire v0
stream, then parses exactly the first n instructions using a stack of
integer expression trees. The tree maps into `AxiomLang.Expr [] .int`.
Both lift/lower identities hold, and the existing compiler emits precisely
the reconstructed prefix. An unsupported cut, a cut past the end or an
insufficient source budget preserves the original stream and fuel. Decode
failure returns `none`. This keeps natural addition traps observable.

Lean proves `AxiomProofs.Recompile.runEncoded_optimizePrefix` for all cuts,
inputs, environments and budgets with the original stack limit and returned
fuel. The execution lemma also covers nonempty initial stacks with sufficient
slack. For every changed stream the instruction and fuel reduction is n − 1,
and the lower bound on bit savings is 10 times floor(n / 2) by the triangle
inequality. These are mathematical bounds in the existing VM and encoding.
They imply neither a host time bound nor global size optimality.

### Reproduction and negative controls

Run from the repository root with Lean 4.36.0.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompilePrefix AxiomProofs.Recompile
lake env lean -DwarningAsError=true tests/RecompilePrefix.lean
```

Both passed. The compiled expression `5 + (-8 + 4) - 3` takes seven
instructions and 56 bits. The earlier whole-program rule leaves it unchanged.
Cutting after five instructions at depth three gives three instructions and
20 bits, returning −2 at adjusted fuel three. With six source steps, both
source and adjusted target exhaust fuel. Giving the target six steps
instead returns −2. Depth two triggers the original overflow. Four fuel
units trigger the original exhaustion. Tests also cover truncated trailing
bits, invalid cuts, parser underflow and suffix traps.

The bounded differential check passed 250 cases, both associations of
three literals in [−2, 2] at their respective depth bounds followed by a
load and subtraction. It compares source and target VM results with an
independent arithmetic expectation, the emitted bits, size bound and fuel.
No elapsed-time measurements were taken.

**Next.** Derive cuts automatically and prove composition across multiple
blocks, including cases that trap before reaching a later block.

## 2026-12-15 · Automatic folding across VM instructions

**Question.** Can one scan discover nested sums at arbitrary offsets without
knowing the environment, even when earlier instructions may trap?

**Hypothesis.** Track the stack height conditional on successful execution.
Defer an integer push only when it fits, combine two deferred trees on
addition, and emit pending values before every other operation or at the
source fuel boundary. Charging one fuel unit per emitted instruction in
that window should preserve every VM outcome. Ignoring occupied slots or
giving the target all the original fuel should yield counterexamples.

**Evidence checked.**

- [Verified Peephole Optimizations for CompCert](https://sandcat.cs.washington.edu/web/papers/peek-mullen-pldi16.pdf#page=6)
  (PLDI 2016), local correctness and §4.4. Adopted separate proofs for
  individual steps and application throughout a program. Register liveness
  and control-flow entry conditions do not fit this straight-line VM. Here
  every stack value and the remaining fuel on continuation must agree.
- [Populating the Peephole Optimizer of a Smart Contract Compiler](https://drops.dagstuhl.de/storage/01oasics/oasics-vol084-fmbc2020/OASIcs.FMBC.2020.3/OASIcs.FMBC.2020.3.pdf#page=3)
  (FMBC 2020), §2. Checked the distinction between observed state and
  additive costs. Kept separate static bit and instruction costs. Rejected
  mining fixed windows for this pass because a typed stack can recover
  arbitrary tree shapes, and VM fuel influences the outcome directly.
- The [2025 EVM validation study](https://doi.org/10.1109/TDSC.2025.3536803)
  [abstract](https://cris.bgu.ac.il/en/publications/secure-optimizations-on-ethereum-bytecode-jump-free-sequences-2/)
  reports bugs in superoptimizer output. This reinforces checking actual
  decoded outputs and negative cases. Its Coq checks supply no certificate
  for this VM. No external compiler or proof was run.

**Proof.** The pass uses the existing IntSum reader and typed source
evaluation. `sweep_lower` proves recognition of every compiled sum with
enough fuel and slack, including with other pending expressions.
`step_height` needs only a successful step. On a trap both executions stop
at the retained instruction. `exec_sweep` relates pending trees to source
stack values and proves equality of complete outcomes, including residual
fuel on continuation. `runEncoded_optimizeAll` covers every environment,
budget and bitstream with the returned fuel and original stack limit.
Malformed suffixes are rejected even at zero fuel. By
`optimizeAll_savings`, each folded addition removes two instructions,
reduces the assigned fuel by two and saves at least ten v0 bits. A trap can
make static savings unreachable. No wall time or general optimality follows.

**Reproduction.** Lean 4.36.0, from the repository root.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileSweep AxiomProofs.RecompilePrefix AxiomProofs.Recompile
lake env lean -DwarningAsError=true tests/RecompileSweep.lean
```

Both passed. The compiled expression `(5 + (-8 + 4) - (7 + -5)) * (3 + 4)`
at stack limit three produced the following results.

| Pass | Bits | Instructions | Result at exact fuel |
| --- | ---: | ---: | ---: |
| Original or whole-program triple | 102 | 13 | −7 |
| One cut at five | 66 | 9 | −7 |
| Automatic | 36 | 5 | −7 |

The test compares the final bits against a hand-written v0 string.
At source fuel 12 the automatic result exhausts its four steps. Giving
it 12 returns −7. For `load 0` followed by `8 + -7` and subtraction,
a two-slot stack overflows with integer input 9. Folding despite the
occupied slot would return 8. A missing slot traps even when later code
shrinks. Natural addition still traps.

The bounded oracle checked 4,455 cases of `(6 - (a + b)) * (c + d)`
with 6 loaded from the environment, four literals independently in
{−2, 0, 3}, stack limits 0–4 and fuel 0–10. Both VM runs agreed with the
arithmetic and budget oracle. All emitted code and fuel matched the
predicted folds at source steps four and eight.

**Observation limit.** In `if true then 0 else ((127 + 1) + -1)`, the VM
evaluates both arms. The source VM stack contains 128 at step five. The
folded code pushes 127 directly. Both return zero. A contract monitoring
every intermediate magnitude or scheduler pause needs a separate proof.

**Next.** Establish a size lower bound within the closed sum grammar and
check the range contract before lowering to fixed-width Wasm.
