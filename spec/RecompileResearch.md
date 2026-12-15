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
