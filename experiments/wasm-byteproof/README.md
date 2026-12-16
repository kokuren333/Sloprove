# Final-byte checks for a tiny Wasm optimization

This experiment verifies specific final WebAssembly binaries for one rewrite:
`(x * x) & 1` to `x & 1` over wrapping 32-bit integers. Each module exports
one function `f(i32) -> i32`, without imports, memory, or branches.

| Generated file | Bytes | Expected verdict against ref.wasm |
| --- | ---: | --- |
| ref.wasm | 41 | Reference |
| opt.wasm | 38 | Equivalent for every i32 input in the model |
| wrong.wasm | 38 | Not equivalent: at x=1, reference 1 and candidate 0 |
| larger.wasm | 42 | Equivalent but larger (reference with a nop) |

## Reproduce offline

Run from this directory with Node.js 24 and the repository's Lean 4.36.0
toolchain. To keep the source tree clean, copy this directory to a temporary
directory before generating the binaries.

```sh
node build.mjs
sha256sum -c SHA256SUMS
lean --run WasmFinal.lean ref.wasm opt.wasm       # equivalent; exit 0
lean --run WasmFinal.lean ref.wasm wrong.wasm     # counterexample; exit 1
lean --run WasmFinal.lean ref.wasm larger.wasm    # equivalent; exit 0
node check-bench.mjs --smoke
```

The CLI compares actual whole-file bytes against a strict allowlist of four
exact modules. Other bytes return exit 2 (unsupported), which does not mean
invalid Wasm. Tests in the Lean source cover appended and truncated bytes.
`equivalent_sound` proves that an equivalence verdict implies equal results for
every one of the 2^32 inputs in the included i32 model. There is a separate
theorem for the counterexample. The displayed axiom audit uses Lean's
`propext` and `Quot.sound`. Size is **not** part of the proof or CLI verdict:
acceptance of `larger.wasm` demonstrates the difference.

The checker is not a general decoder, validator, optimizer, or Proof Gate
component. It does not prove that Node/Chromium or all Wasm implementations
refine the model. No Sloprove VM, kernel, verifier, or trust boundary is changed.
The Node command instantiates the generated Wasm, checks 65,553 sampled inputs
and a known counterexample, and is separate from the Lean proof.

## Runtime is a separate question

`node check-bench.mjs` measures warmed Node-to-Wasm calls across seeded
balanced pairs, including the JS loop and call overhead. On Node 24.24.0
(V8 13.6), three local runs gave paired median reference/optimized ratios of
1.038x, 1.052x, and 1.034x, with noisy reversals. That does not establish a
general speedup. The reproducible size change here is 41 to 38 bytes; the
function body drops from five to three instructions, excluding the final END.

Primary references: [WebAssembly Core Specification](https://webassembly.github.io/spec/core/)
(binary encoding and integer operations), [Lean language reference](https://lean-lang.org/doc/reference/latest/).
