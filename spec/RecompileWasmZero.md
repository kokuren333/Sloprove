# Watris active data removal · 2026-12-16

The pinned proposal saves **279 of 2987 bytes (9.34%)**. It removes the
seven-byte header and 272 zero bytes of active segment 2. The data count
inside section 11 falls from three to two. Both section lengths still use
two bytes. The memory result requires a fresh zero destination. No game
code ran in this study.

## Evidence and decision

- [W3C WebAssembly Core 2 draft, instantiation step 16 and memory instructions](https://www.w3.org/TR/2024/WD-wasm-core-2-20240402/)
  was checked on 2026-12-16. Active segments initialize in order and are
  dropped before start. An emptied segment still occupies an index.
  Preserve the order and reject observed indices or passive reads.
  Dropping an entry can invalidate a reference or retarget it.
- [Binaryen MemoryPacking, lines 237–242 and 280–308](https://chromium.googlesource.com/external/github.com/WebAssembly/binaryen/%2B/db30c15f6f0a83950c802411ab11ecfe24c8d8df/src/passes/MemoryPacking.cpp)
  was checked on 2026-12-16. Imported memory needs a zero guarantee.
  A trap can expose earlier writes to its owner. Keep the memory on
  failure and rule out earlier overlaps even when both writes contain
  zeros. This design reference differs from the measured Binaryen 119.

Reject inferring freshness from the payload or the import type. A host
byte of 7 at 6800 becomes 0 in the original and remains 7 after removal.
A prior nonzero write breaks the transformation even on a zero host.
Skipping an out-of-bounds write can turn failure into success.

## Proof contract

In `AxiomProofs.Recompile.Wasm.Zero`, `elide` compares two ordered lists
of active writes to memory 0 with a common prefix and arbitrary common
suffix. Offsets are already evaluated natural numbers. Each write checks
the exclusive end against the byte limit before copying. Equality includes
the termination tag and entire memory even when another write traps.
The omitted write must fit, contain only zeros and cover initially zero
bytes untouched by the prefix. No assumptions about other host bytes.

`check_iff` characterizes the executable check exactly. It additionally
requires all predecessors in bounds and positive evidence for fresh zero,
no passive reads and no segment index uses. Unknown evidence fails.
`check_sound` transfers acceptance to memory equality. The evidence
fields are caller assertions. The snapshot is checked independently.
Neither the memory model nor these assertions establish module validity.

`watris_iff` specializes the check to arbitrary payloads of the three
specified lengths. `watris` proves the memory equality for a replicated
zero payload. `propose_sound` binds every successful proposal to the two
exact byte frames, both lengths, zero host span and payload, and a common
successful memory result. File and memory coordinates below are half-open.

| Index | File payload | Memory | Action |
|---|---|---|---|
| 0 | [2402,2571) | [6560,6729) | retain |
| 1 | [2577,2633) | [6736,6792) | retain |
| 2 | [2640,2912) | [6800,7072) | remove |

The fixed frame preserves the first 2391 and last 75 bytes verbatim.
These regions are unconstrained by the theorem. A decoder must establish
the section boundary, active headers, memory import and limits, absence
of stale data-count metadata, passive reads and index uses. Validate both
modules and establish exclusive initialization with the actual snapshot.
Reject unknown obligations. The model excludes write events, concurrent
observers, start execution, imports during gameplay and traces. AxiomVM
does not model this Wasm heap. No VM semantics or gate changed.

## Certificate and reproduction

Use `wasm_zero.certificate` in [Recompile.json](Recompile.json) for
`sloprove-wasm-v1`, pass `elide-zero-active-v1`. Require exact hashes,
sizes, indices and ranges. Recompute the checks. Set `fresh_zero` only
under an explicit host contract. Call `Recompile.Wasm.Zero.Watris.propose`
with evidence and the initial byte function and compare its result with
the entire candidate. Any mismatch or missing fact refuses the certificate.
The Lean test assumes the positive facts for the pinned comparison and
uses a zero snapshot. Hash verification and JSON handling are external.
Acceptance grants no execution or fallback permission.

Lean 4.36.0, from the repository root. The self-contained controls include
six proved counterexamples, every single dirty host or payload position,
24 changed header positions, changed output bytes, truncation, extension,
missing evidence, false flags, boundary cases and traps.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmZero
lake env lean -DwarningAsError=true tests/RecompileWasmZero.lean
env -u SLOPROVE_WASM_FIXTURES lake env lean -DwarningAsError=true --run tests/RecompileWasmZero.lean
```

Optional pinned replay with the environment variable set to the supplied
directory. The hash comparison uses jq 1.8.1. Binaryen 119
(`version_119-69-g34906bfbc`) checked all four modules. Disassembly showed
one imported page with maximum one, constant active offsets and no
`memory.init` or `data.drop` instructions. This is an empirical check.
The file reads in the Lean test request at most 2988 and 2709 bytes.

```sh
set -eo pipefail
jq -r '.wasm_zero.certificate | (.input_sha256 + "  original.wasm"), (.output_sha256 + "  pilot.wasm")' spec/Recompile.json |
  (cd "$SLOPROVE_WASM_FIXTURES" && sha256sum -c -)
(
  cd "$SLOPROVE_WASM_FIXTURES"
  sha256sum -c SHA256SUMS
  wc -c original.wasm pilot.wasm normal.wasm binaryen.wasm
  for module in original.wasm pilot.wasm normal.wasm binaryen.wasm; do
    wasm-opt --quiet "$module"
    wasm-opt "$module" --metrics --quiet | grep 'memory-data'
    wasm-dis "$module" | grep -E '\(import .*\(memory|\(memory.init|\(data.drop|^ \(data ' | cut -c1-49
  done
)
lake env lean -DwarningAsError=true --run tests/RecompileWasmZero.lean
```

Upstream [Watris sources at a79314df03c7c859239f81a3958152c09c3aeaf9](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris/src).
Build provenance from the fixture, with Clang 20.0.0git and LLD 20.0.0
(LLVM `50866e84d1da8462aeb96607bf6d9e5bbd5869c5`). The build commands
below describe independent reproduction in a separate directory with
the four source files and matching toolchain. This study used the supplied
binaries. The final pipeline independently reconstructed the output hash
from the pinned input without writing a binary.

```sh
clang-20 --target=wasm32 -ffreestanding -nostdlib -DNDEBUG -Oz -flto main.c utils.c \
  -Wl,-zstack-size=1024,--no-entry,--import-memory,--initial-memory=65536,--max-memory=65536,--global-base=6560,--strip-all,--gc-sections,--lto-O3 -o original.wasm
wasm-opt -Oz --strip-producers original.wasm -o normal.wasm
wasm-opt -Oz --zero-filled-memory --strip-producers original.wasm -o binaryen.wasm
sha256sum original.wasm normal.wasm binaryen.wasm
{ head -c 2391 original.wasm; printf '\013\357\001\002'; tail -c +2396 original.wasm | head -c 238; tail -c 75 original.wasm; } | sha256sum
```

## Size comparison and handoff

| Artifact | File bytes | Active payload bytes | SHA-256 |
|---|---:|---:|---|
| Original | 2987 | 497 | `86704bb0cd1c6f56d6f3de0c49af77a6011a15ad0e545132535894e470b1eca2` |
| Pilot | 2708 | 225 | `b04b9be52dbda4c9902390048450db0cbb6c22d25d7a4e6a7d6751ea44f29f74` |
| Normal Binaryen | 2980 | 497 | `f663079d958225b7aa4dac92302df177cb700d66b3a294aeb9c1940a28186ea0` |
| Zero-filled Binaryen | 2699 | 223 | `0aa0223b66c5e3f59e14c1bdad6e1457f95690aa7acd549d7eaff3e5dcae9d03` |

For the explored original and pilot under the fresh-span contract, the
pilot wins both static size coordinates. It beats normal Binaryen by
272 file bytes and loses to zero-filled Binaryen by nine. Seven bytes
come from the shorter prefix shared by the Binaryen variants. The other
two are trailing zeros at 6728 and 6791, outside the required fresh span.
The following comparisons passed in the fixture directory.

```sh
cmp -n2384 normal.wasm binaryen.wasm
cmp -i2391:2384 original.wasm normal.wasm
cmp -n168 -i2402:2395 original.wasm binaryen.wasm
cmp -n55 -i2577:2569 original.wasm binaryen.wasm
cmp -i2912:2624 original.wasm binaryen.wasm
od -An -tu1 -j2570 -N1 original.wasm
od -An -tu1 -j2632 -N1 original.wasm
```

Neither Binaryen candidate has this certificate. Keep the stronger
zero-filled contract separate. Product can compare its proposed bytes
before publication. Evaluation still needs independent pinned trace
equality and a separate LLVM comparison. No speed, global minimum,
whole-module equivalence or runtime selection follows from these sizes.
