# Add an offline NES cartridge layout inspector for mapper 0

2026-12-15 · Reviewed the preliminary comparison and checked both primary
works before implementing the [local inspector](nes/README.md).

- [JSNES ROM loader](https://raw.githubusercontent.com/bfirsh/jsnes/master/src/rom.js)
  accepts typed arrays. `ROM.load` tests byte 7 with mask 0x0c against
  0x08 for NES 2.0 and skips 512 bytes for a trainer. Its bank copies
  stop at EOF and can leave zero-filled tails before setting `valid`.
  `_loadINES1Header` drops the upper mapper nibble if bytes 8–15 contain
  nonzero data. We refuse those headers and require exact length before
  exposing any ranges. Emulator acceptance cannot establish completeness.
- [FCEUX iNES Header Editor](https://fceux.com/web/help/InesHeaderEditor.html)
  exposes mapper, mirroring, RAM and region, with Restore and Save As
  for correcting old headers. Its documentation warns that edits can
  break loading. We display declared fields and decline repair. Neither
  workflow establishes authenticity or playability.
- [iNES layout](https://www.nesdev.org/wiki/INES) specifies a 16-byte header,
  16 KiB PRG units and 8 KiB CHR units, with optional trailers and extensions.
  This profile excludes them, including legitimate region metadata.

Chose one layout function shared by byte views and a bounded File slice.
Reading only the header and size avoids loading game data. Rejected an
emulator fallback. The first-use priority is opening an owned file offline
without installation. The marketing fuel 4 versus 5 regression with normal
Lean imports remains in the backlog.

## Local checks

- `node product/nes/smoke.js` exited 0 on Node 26.13.1. Both byte views
  and Blobs passed 16 accepted and 63 refused cases. The 24,592-byte
  fixture gave offsets 16 and 16,400. Removing one byte gave `truncated`.
  Setting byte 6 to 0x10 gave `unsupported_mapper`. A simulated file over
  8 GiB requested only bytes [0, 16). Read failures gave `read_error`.
  A separate Node check matched the documented JSON and varied bytes 6
  and 7 across all 65,536 combinations on this fixture. Only byte 6 in
  0–3 with byte 7 zero passed. Local HTML asset and ID checks also passed.
- Node File objects and a DOM stand-in exercised the picker handler,
  both example buttons, table clearing and a late read after reselection.
  Chrome could not start under the workspace sandbox and automatic review
  rejected the retry. Native picker behavior, local script permissions
  and rendering remain untested. No owned cartridge was needed or run.
- `python3 -B product/smoke.py` exited 0 on Python 3.14.4 and Lean 4.36.0.
  The CLI folded 38 to 36 bytes with result 8192 and fuel 79. Refusals,
  limits and preservation of existing files passed. No Wasm was executed.

This JavaScript checks header declarations and file size only. It has no
Lean proof. No full verification gate, deployment, performance or adoption
assessment was run here.

## Handoff

The checkout had no NES inspector. Public branch lookup did not list
`web/rom-lab` and its evidence lookup returned 404. Its current contents
and integration remain unconfirmed. That lane can route an NES File to
`inspectNESFile` and consume [nes-layout-v1](nes/README.md#integration)
without coupling this tool to GB/GBC execution or Boolean operations.

**Research request** — specify exact-length admission for one or two PRG
banks and zero or one CHR bank. Prove the two half-open segments are
contiguous, in bounds and end at EOF, including the empty CHR case.
Please supply a one-byte-short counterexample for each bank combination.

## Earlier optimizer increment

2026-12-15 · [WABT wat2wasm](https://github.com/WebAssembly/wabt/blob/main/src/tools/wat2wasm.cc)
validates WAT by default, supports `-v` and names output with `-o FILE`.
[Binaryen wasm-opt](https://github.com/WebAssembly/binaryen/blob/main/src/tools/wasm-opt.cpp)
offers `-O3 -o FILE`, size-based `--converge` and execution via `--fuzz-exec`.
Neither validation nor size convergence proves equivalence. Kept JSON preview
and exclusive output creation with `Wide.recompile` as the only transform.

The original quickstart and 20 smoke invocations passed, including signed
and maximum-sized inputs, a second pass, malformed modules, collisions
and stack or magnitude refusals. The fixed profile caps input at 155 bytes,
stack depth at three and magnitude at 20000 with 81 source steps. Proofs
cover the restricted model and VM contract only. CLI glue and general Wasm
remain outside them. Independent depth-three and depth-four fixtures
remain useful for separating stack and magnitude diagnostics.
