# Watris size and differential replay

Use Linux and Node 26.13.1. Set `SLOPROVE_WASM_FIXTURES` to the supplied
read-only directory. From the repository root run

```sh
node marketing/bench/watris.mjs --fresh-zero
node --test --test-isolation=none marketing/bench/watris.test.mjs
```

The [runner](watris.mjs) emits one `sloprove-wasm-v1` object on stdout.
Only the exact flag above is accepted. A missing flag, bad pin, invalid
module, trap, budget violation or disagreement exits 1 with failure JSON.
Only the live test skips if the directory variable is unset. No arbitrary
module argument, module creation on disk, optimizer invocation or rebuild.
The [recorded result](watris-results.json) contains digests and aggregate
counts. No sprites, text, saved games or memory dumps are published.

## Comparison on a fresh page

| Supplied wasm32 file | Total bytes | Code | Data | Saved vs original |
| --- | ---: | ---: | ---: | ---: |
| original.wasm | 2987 | 2218 | 521 | 0 |
| normal.wasm, Binaryen Oz | 2980 | 2211 | 521 | 7 |
| pilot.wasm, Sloprove pilot | 2708 | 2218 | 242 | 279 |
| binaryen.wasm, Binaryen Oz with zero-filled memory | 2699 | 2211 | 240 | 288 |

All four passed Node validation. Sizes include section IDs and length
fields. The other 248 bytes match exactly. The pilot removes the last
active segment at index 2, saving 272 zero bytes and seven header bytes.
The first two writes and code are byte-identical to the original.
The normal Binaryen build retains the original data section. Both
Binaryen builds have identical code. Compared with the pilot, only
zero-based defined bodies 2 and 4 differ, including length prefixes.
They shrink from 1397 to 1392 and 300 to 298 bytes respectively. The
zero-filled build also shortens each retained payload by one trailing
zero. No claim about instruction semantics follows from section sizes.

| Set one byte to 1 before instantiation | Differ from original at instantiation | Differ after start |
| ---: | --- | --- |
| 6728 | binaryen | binaryen |
| 6791 | binaryen | binaryen |
| 6800 | pilot, binaryen | none |
| 7071 | pilot, binaryen | pilot, binaryen |

Each row uses new instances and compares the full page. These are
deliberately inadmissible hosts for the fresh-page experiment. The first
two rows lie outside the pilot's removed interval. The last two show
why checking only the beginning of the interval or only the state after
`start` misses discrepancies. The controls stop before gameplay.

## Exact condition for the pilot

The [standalone proof](../pr/WatrisHost.lean) uses Lean 4.36.0 and
imports only `Init`. Run separately from the repository root.

```sh
lean -DwarningAsError=true marketing/pr/WatrisHost.lean
```

For an arbitrary shared 65536-byte host page, write the same arbitrary
169 bytes at 6560 and 56 bytes at 6736 in that order. The original
then writes 272 zeros at 6800. Each write requires a proof that its
end fits the page. The earlier writes end at 6729 and 6792, so the
pilot leaves the initial bytes at 6800 through 7071 untouched.

- `differs_iff` identifies every differing address as exactly one
  in [6800,7072) where the initial byte was nonzero. This includes
  multiple simultaneous differences and all nonzero byte values.
- `equal_iff` gives whole-page equality exactly when that interval
  starts zero. Bytes elsewhere can have any initial value.

Both dependency reports list only `propext` and `Quot.sound`.
See [coverage and exclusions](../pr/watris-host.json). This model
starts with fixed in-bounds writes. It does not decode files, certify
host state, address possible traps in other plans or account for
observations of data indices or individual writes. The Node runner
does not invoke Lean. Its explicit freshness requirement still applies.

The runner records a separate `checks.initialization_sweep` for
the pinned original and pilot only. It compares 275 independent pairs
before calling any export. One clean pair matched. For each address
from 6799 through 7072 inclusive, a new pair received a 1 at that
address on otherwise zero pages. At each of the 272 interior addresses,
the original read back 0 and the pilot 1. The complete prefix and suffix
matched. At both adjacent addresses the 1 survived in both modules and
the pages matched. These probes never enter gameplay. They cover one
injected value and one position at a time.

## What the runner checks

1. Read ten regular files, at most 16 KiB each, using the bounded reader
   in [capture.mjs](capture.mjs). Require the exact revision plus LF in
   `upstream` and one lowercase SHA-256, two spaces and the exact name in
   `SHA256SUMS` per pinned file. Compare all four source and four module
   hashes with constants before any Wasm API. No supplied scripts run.
2. [Inspect](watris-layout.mjs) the exact section sequence
   1, 2, 3, 6, 7, 10, 11, 0 with minimal one- or two-byte sizes.
   Require nine defined bodies, two or three active flag-zero segments,
   positive constant offsets in [128,8192) and complete consumption.
   Refuse a data count section. With validation this excludes code
   references to data indices. Check page bounds, retained payloads,
   disjointness from the cut and all 272 zero bytes. No fallback for
   unknown evidence. Each clean instance imports its own checked zero
   page, initial and maximum one page. Compare the complete initial
   state with an independent application of the ordered writes.
3. For seeds 1, 17, 257 and 65537, instantiate all four, call `start`
   once and run 1024 `update` calls. Before each update replace the seed
   state with (1664525 × state + 1013904223) modulo 2³². Use the top
   three bits to index [0,1,2,16,32,64,128,0] and set gamepad byte 22.
   A changed update means memory differs from immediately **after**
   input injection. The game changed memory on 4070 of 4096 updates.
4. Compare all 65536 bytes directly and compare the ordered calls at
   instantiation, after start and after every update. Each call records
   its name, i32 arguments, drawing colors when applicable, copied
   payload and return value. The shim accepts up to 256 calls per step,
   8×8 1bpp unflagged sprites, NUL-terminated text within 32 bytes and
   four-byte disk requests. Disk starts empty per instance. Drawing and
   sound have no side effects. There were 210145 calls per build and no
   disk writes. Synthetic tests cover the disk write path separately.
5. After direct comparison, hash each reference step as compact JSON
   `[step,input,calls]` plus LF followed by the fixed page. Steps −2 and
   −1 represent instantiation and start with input zero. Digests make
   replay drift visible across runs. They never decide pairwise equality.

These limits bound the inputs and host work. There is no instruction
fuel meter. Execution is restricted to the pinned binaries. This
headless trace excludes rendered pixels, audio output, internal globals,
unobserved intermediate stores and other hosts or inputs. No speed,
official benchmark score or proof of gameplay equivalence follows.

## Which evidence applies

At research `a86b4196aee71486a633df3231eefb68f76b4834`, `check_sound`
relates ordered initialization including the memory visible at a trap.
`watris` and `propose_sound` concern a specific pair of layouts and
successful common memory under required evidence, including zero host
bytes throughout [6800,7072). The surrounding decoding and evidence
remain caller obligations in that snapshot. Segment identities and
individual writes are outside this model.

The inspected supervisor wrapper requires the pinned input, freshness
flag, candidate, successful Lean exit, exact acceptance line and empty
stderr. Its proposal uses an all-zero model. A user's actual host is
outside that check. Separately, the published research handoff
`0e06ba18` describes bounded section framing and Product `2766fbd5`
reports mandatory Lean acceptance before output. Neither handoff
establishes how the supplied pilot file was produced. This runner
executes neither CLI nor Lean. Its empirical checks cannot certify
the wrapper, a deployed host, general Wasm or performance.

## Build provenance

The [upstream example](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris)
uses `src/main.c`, `utils.c`, `utils.h` and `wasm4.h` from that revision.
The JSON pins all eight source and Wasm digests. The following commands
document the supplied build recipe in a separate source directory.
They are outside the runner and were not executed for this measurement.

```sh
clang --target=wasm32 -ffreestanding -nostdlib -DNDEBUG -Oz -flto main.c utils.c -Wl,-zstack-size=1024,--no-entry,--import-memory,--initial-memory=65536,--max-memory=65536,--global-base=6560,--strip-all,--gc-sections,--lto-O3 -o original.wasm
wasm-opt -Oz --strip-producers original.wasm -o normal.wasm
wasm-opt -Oz --zero-filled-memory --strip-producers original.wasm -o binaryen.wasm
```

The supplier's private pilot command was
`python3 -B pilot.py original.wasm -o pilot.wasm --fresh-zero`.
For independent byte comparison the exact target consists of the
original 2391-byte prefix, section 11 with payload size 239 encoded
as minimal unsigned LEB128, count 2, original byte range [2395,2633)
and original suffix [2912,2987). Only the supplied pinned pilot was run.

Local probes `clang --version`, `wasm-ld --version`, `wasm-opt --version`
gave Clang 20.0.0git, LLD 20.0.0 and Binaryen 119
(`version_119-69-g34906bfbc`). These identify available tools without
attesting the original build. The independent [LLVM comparison](FIB2.md)
remains a separate kernel experiment with no supplied Sloprove output.
