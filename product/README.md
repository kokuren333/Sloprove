# Sloprove Optimizer

## v0.1 Wasm size pass

From the repository root on Linux use Python 3.8+, Node, the pinned Lean
4.36.0 on PATH and a writable `product/`. Set `SLOPROVE_WASM_FIXTURES` to the
[pinned fixture directory](WASM.md#rebuild-the-comparison) containing
the [Lean sources](WASM.md#lean-acceptance) under `gate/proofsrc`, or set
`SLOPROVE_WASM_PROOFS` separately. Use new output names.
Use `--fresh-zero` only if the host supplies entirely zeroed imported memory
at every instantiation. The CLI cannot check that promise.

```sh
python3 -B product/sloprove.py optimize "$SLOPROVE_WASM_FIXTURES/original.wasm" --target wasm --objective size --fresh-zero -o product/out.wasm --report product/result.json
python3 -B product/sloprove.py verify-report "$SLOPROVE_WASM_FIXTURES/original.wasm" product/out.wasm --report product/result.json --fresh-zero
```

The second command [rechecks the optimized pair](WASM.md#recheck-an-optimized-pair)
against the unsigned UTF-8 JSON report (8 KiB maximum). It requires its
own host assertion, rebuilds the pinned Lean checker and prints a verdict
to stdout. It leaves the three supplied files untouched.

Watris shrank from **2,987 to 2,708 bytes**. The pass checks a final
active zero segment in one unshared memory32, within a 1 MiB binary,
32 sections, 128 imports and 1,024 data segments. Node validates each
binary with a five-second timeout. No caller module is instantiated.
Changed output requires the exact Watris layout and a fresh Lean build and
comparison within 60 seconds. The theorem covers byte reconstruction and
modeled initialization. The host promise, parser, CLI and game execution
remain outside it. See the [contract, replay and comparison](WASM.md).

Run `python3 -B product/wasm_smoke.py` for the focused gate or
`python3 -B product/smoke.py` for all product checks including this one.
Both require Node. Without local fixtures the synthetic checks still run.
Without the proof closure the CLI refuses changes.

## Earlier tools

For the L0 benchmark pilot, [compile and replay signed max8](MAX8.md)
through AxiomVM and two scalar x86-64 reductions, with an
[optional signed SSE2 reduction](MAX8.md#optional-signed-sse2-replay).

For Sloprove OS, [create a stream alert app and replay cooperative scheduling](os/APP.md)
or [plan a signed RV64I threshold offline](os/README.md). Both use the
existing Lean recompiler and accept an optional bounded proposal.

Fold a small, closed WebAssembly sum into one signed constant. Use an owned
regular file for which replacement is permitted and instruction steps are
unobserved. The CLI never instantiates a module or calls its export.

For an owned `.nes` file, open [the offline NES inspector](nes/index.html)
in a local browser. See the [mapper 0 profile and JSON interface](nes/README.md).
This separate tool needs neither Lean nor Python.

For the original Crossing GBA maze, use [Sloprove Retro Harness](retro/README.md)
to export a Godot data pack, edit the board and rebuild the game offline.

## Lean sum optimizer quickstart

From a clean checkout, run at the repository root with Python 3.8+ (standard
library), the pinned Lean 4.36.0 already on PATH and a writable `product/`.
No package installation, network access or prior build is needed.

```sh
python3 -B product/sample.py product/input.wasm
python3 -B product/optimize.py product/input.wasm
python3 -B product/optimize.py product/input.wasm -o product/folded.wasm
```

The sample computes 8191 + 1. Expect **38 → 36 bytes**, signed result **8192**
and output fuel **79**. Substitute your own input path in the last two commands.
The first optimizer call only reports. The second creates a new file.
Both the generator and optimizer refuse to overwrite an existing path, including
the input. Use fresh names to repeat. An interrupted write or I/O failure
can leave an incomplete new file. Check the exit code before using it.

For a disposable test of the Lean CLIs and native max8 replay, run
on Linux x86-64 with GNU objdump and GCC or Clang installed.

```sh
python3 -B product/smoke.py
```

The `optimize.py` launcher compiles the nine local imports into a temporary directory for
each invocation, then calls `lean -DwarningAsError=true --run product/Optimizer.lean`
with your arguments. The smoke test exercises the max8 launcher separately,
shares imports between Wasm and OS checks and cleans up temporary files.
The `optimize.py` launcher does no Wasm processing.

## Reading the Lean sum report

The CLI prints one JSON object to stdout. Use `--help` for text usage.

| Exit | Status | Meaning |
| --- | --- | --- |
| 0 | `accepted` | `input_bytes`, `output_bytes`, signed `result` and `output_fuel` describe the selected module. `written` is true only after successful output. |
| 1 | `refused` | `reason` is `too_large`, `unsupported_module` or `vm_limits`. No output is opened. |
| 2 | `error` | Check usage, readable input and a fresh writable destination. `output_exists` includes attempts to write in place. |

Unavailable fields are null. Toolchain or build failures occur before the CLI
starts and may produce diagnostics without JSON.

## Lean sum admission and limits

- The exact version 1 envelope contains type, function, export and code sections,
  one function exported as `f : () → i32`, zero locals and a final `end`.
  No imports, memory, custom sections, extra exports or trailing bytes.
- At most 155 module bytes and 123 instruction bytes before `end`. Only
  `i32.const` and `i32.add` forming one complete expression. Each sum leaf
  is in [−8192, 8191]. Signed LEB128 must be minimal. A standalone literal
  can also use three bytes, subject to the same VM cap. Valid Wasm outside
  this grammar and malformed bytes both yield `unsupported_module`.
- `limits` reports the fixed contract. Three stack slots and absolute value
  at most 20000 apply at every VM instruction boundary, including intermediate
  sums. A smaller final result cannot rescue a failed source check.
- Each CLI invocation grants 81 source VM steps. At least two bytes per
  constant and one per add allow at most 41 constants and 40 adds. The
  assigned output budget preserves unused fuel, subtracting two per add.
  Reprocessing the sample output gives identical bytes with a fresh budget
  of 81. Fuel is a VM model quantity, unrelated to engine metering or time.

[Wide.recompile](../src/AxiomLang/RecompileWasmWide.lean) alone selects output
bytes and fuel. The report gets its signed result from `Wide.run` on that
literal. [The existing proofs](../proofs/AxiomProofs/RecompileWasmWide.lean)
relate successful replacement to the restricted model and VM contract.
See the [format](../spec/RecompileWasm.md) and [Wide extension](../spec/RecompileWasmWide.md).
The proofs do not cover CLI glue, file handling, general Wasm, engines,
deployments, performance or demand.
