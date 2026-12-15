# Add Sloprove Optimizer CLI for bounded Wasm sums

2026-12-15 · First product increment. Reviewed the preliminary comparison
and checked both upstream implementations independently.

## Prior work and choice

- [WABT wat2wasm](https://github.com/WebAssembly/wabt/blob/main/src/tools/wat2wasm.cc)
  parses WAT, validates by default and writes binary. `-v` adds encoding detail,
  `-o FILE` names the destination and omission derives a name from the input.
  Even valid output can include debug names or padded lengths outside the
  Sloprove grammar. Conversion alone establishes no folding equivalence.
- [Binaryen wasm-opt](https://github.com/WebAssembly/binaryen/blob/main/src/tools/wasm-opt.cpp)
  takes a binary input and runs passes, for example with `-O3 -o FILE`.
  `-c` / `--converge` repeats until encoded size stops decreasing. That
  stopping rule proves neither minimality nor semantic preservation.
  `-fe` / `--fuzz-exec` executes functions before and after optimization
  to find discrepancies, incompatible with inert file handling.

Kept positional input and explicit `-o` with exclusive creation. Default to
a JSON preview so inspecting a file cannot replace it. Rejected a Binaryen
fallback because its passes would introduce a second transformation outside
the existing `Wide.recompile` contract. Neither upstream tool was run.

## Local checks

Lean 4.36.0, Python 3.14.4, Linux. `python3 -B product/smoke.py` exited 0.
All 20 CLI invocations used a fresh temporary import build shared across
cases, with warnings treated as errors. Independently framed expected bytes
matched for 8191 + 1 (38 → 36 bytes, 8192, fuel 79), its second pass
(same bytes, fresh fuel 81), −3, 20000 and a 155-byte sum (104, fuel 1).
Subtraction, padding, a wide sum leaf, truncation, 156 bytes, a fourth
stack slot, 20001 and an intermediate 24573 all refused without output.
Input and existing destination bytes survived collision tests. Missing
input, directory input, incomplete arguments and missing output directory
gave explicit errors.

Also ran the [quickstart](README.md#quickstart) with temporary paths and
`python3 -B product/optimize.py --help`. The preview created no module and
`-o` produced the expected 36 bytes. No Wasm was executed.

The fixed three-slot, 20000-magnitude policy follows the Wide regression
profile. The 81-step budget covers the largest instruction count. The
launcher rebuilds local imports per call. These tests cover CLI behavior
on fixtures only. The proofs concern the restricted model and VM contract.
No full verification gate, general Wasm, deployment, performance or demand
assessment was conducted.

**Next for the research lane** — supply an independently generated pair of
owned fixtures for the same sum at stack depths three and four, with expected
bytes and peak values. Use them to check whether a more precise refusal
diagnostic can distinguish stack exhaustion from magnitude overflow.
