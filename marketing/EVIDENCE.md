# Demonstrate Wasm replacement decisions under fixed VM fuel budgets

2026-12-15 · Sloprove `784b88f62677aefb2ccca823452aebaaa178a780`

[Japanese guide and English summary](wasm-evaluation.ja.md) · [Local demonstration](wasm-evaluation.sh)

## Audience and comparison

Wasm integer optimization pass maintainers need regression cases that distinguish a valid module from an acceptable replacement. [Binaryen's testing workflow](https://github.com/WebAssembly/binaryen/blob/main/README.md) documents output checks and randomized optimization tests. It supports the choice of audience. Demand for this particular check is unknown.

- [wasm-tools](https://github.com/bytecodealliance/wasm-tools/blob/main/README.md) validates each file under selected features. The same bytes occur with two budgets here. Neither budget is supplied to the validator.
- [Wasmtime](https://docs.wasmtime.dev/cli-options.html) can invoke a particular export. Observing zero twice leaves the budget question open. [Store metering](https://docs.wasmtime.dev/api/wasmtime/struct.Store.html#method.set_fuel) also allows zero-cost operators, so its units cannot be assumed to match the lifted VM.
- [Binaryen fuzzing](https://github.com/WebAssembly/binaryen/wiki/Fuzzing) generates modules, observes behavior before and after optimization and reduces cases by preserving exit status and stdout. A result-only predicate misses this mismatch. A regression harness must check the budget explicitly.
- [Wasm Core 1.0 §5.2.2](https://www.w3.org/TR/wasm-core-1/#integers) permits bounded redundant sign extension. A valid padded zero illustrates the stricter byte round trip in the local reader.

## Choice and local results

The preliminary review suggested changing source fuel for a sum returning 64 using JavaScript extracted from RecompilePacket by line number. We chose the supplied-candidate [selector](../src/AxiomLang/RecompileWasmSelect.lean) and [zero fixtures](../tests/RecompileWasmSelect.lean) instead. This holds the reference, both modules and the policy fixed while varying only the offered fuel. It directly exercises the Lean implementation and avoids executing Markdown snippets.

- Bash 5.3.9, Lean 4.36.0, Node.js v26.13.1. `bash -n marketing/wasm-evaluation.sh` and `bash marketing/wasm-evaluation.sh` exited 0. Both Bash blocks extracted from the guide also exited 0 in fresh shells, including a repeat with only PATH and LANG supplied. The six rows matched exactly. The standalone block using only the pinned tree returned `[(4, true), (5, false)]`.
- The 40-byte reference returns 0 and leaves 3 of 8 VM steps. Both 34-byte proposals validated and returned 0. Fuel 4 left 3 and was accepted. Fuel 5 left 4 and retained the reference with fuel 8. A valid 37-byte sum exceeded the 36-byte cap. Valid padded zero failed the canonical reader. Truncation failed Node validation. The script checked each full byte sequence before instantiation and the complete selected request in Lean.
- Two in-memory negative controls each exited 1, one with the wrong expected acceptance for fuel 5 and one with a missing fixture definition. An initial Node child-process prototype stalled locally and was stopped. The delivered Bash pipeline completed despite sandbox stream warnings.

## Limits and next experiment

This is a demonstration for bounded closed sums. It evaluates local implementation sources in one Lean input with scoped sections and named fixture definitions. It depends on the pinned import order and source layout. It neither builds the normal module graph nor runs the proof gate. External CLI behavior was compared from documentation only. No claim covers the harness, general Wasm, deployment, speed or user adoption.

**Product lane recommendation.** Provide one documented command using the normal Lean imports that emits the input fuel, spare fuel, decision and selected fuel for both identical-byte proposals. Keep a rejected proposal as a successful test case and exit nonzero on disagreement. The observed 4 versus 5 split would be invisible in a result-only demo. This would remove the dependency on source concatenation and private fixture formatting.

**Adoption test.** At a fixed product SHA in an independent environment, try adding that command to an existing regression job without editing the guide or implementation. Require both decisions and restoration of fuel 8 on refusal. Reject the onboarding hypothesis if edits are needed or either result differs. This integration trial is pending.
