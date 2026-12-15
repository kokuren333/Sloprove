# Distinguish ROM Lab candidate plans from executed replacements

2026-12-15 · [Japanese and English evaluation](rom-lab-evaluation.ja.md) · [Local IR check](rom-lab-ir.py)

## Public workflows checked for this milestone

After reading the preliminary review, I checked the upstream workflows and the separate ROM Lab revision. Two developer reports narrowed the audience to authors testing an offline browser build of their own Game Boy demo.

- [GB Studio issue 793](https://github.com/chrismaltby/gb-studio/issues/793) reported a blank screen opening an exported page directly while the hosted version worked. Start with a cold file open and count attempted external requests. This historical report says nothing about current prevalence.
- [GB Studio issue 2265](https://github.com/chrismaltby/gb-studio/issues/2265) describes a one-sided audio test exposing a channel swap in the web player. Compare emitted bytes separately from playback. It does not establish a ROM Lab defect.
- [binjgb](https://github.com/binji/binjgb/blob/main/README.md) configures `ROM_FILENAME` in `simple.js` and serves JS, Wasm, HTML, CSS and a cartridge, optionally in an iframe. This provides an embedding baseline. ROM Lab's off switch still uses its modified core, so it cannot measure parity with stock binjgb.
- [romdev](https://romdev.org/) documents scripted input sequences and advertises frame comparisons for static recompilation including GB. Its illustrated comparison is NES. Frame agreement alone would be a weak differentiator. [gb-recomp](https://github.com/agnt-gg/gb-pokemon-rom-to-wasm) lifts fixed-ROM SM83 blocks to Wasm and interprets timing-sensitive or banked code against live memory. Fallback already has precedent. Count actual calls separately from candidate types.
- [N64Recomp](https://github.com/N64Recomp/N64Recomp) uses symbols and metadata to generate C functions and resolves `jalr` through runtime `LOOKUP_FUNC`. A deduplicated byte-pair key in ROM Lab identifies neither a function nor an executable address. Avoid claims about porting an entire game.

## Decision and limits of the pinned workflow

Marketing starting point `9df6d4303316b04d4129bfb34c39ff949fd2d12b` predates this guide. The separate [web/rom-lab README](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/README.md) and related sources were available for read-only review at `6cc7777180bd9be89ea75fa2b19d620fee0ad8fb`. That Git object is absent locally. Emscripten and Python Playwright were unavailable. No remote code was executed, no cartridge or HTML supplied, no browser or sibling build run and no sibling counts reproduced.

Use the existing [IR export](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/page.html) as a small local exercise. Reject estimating runtime coverage from the export. [lift](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/compiler.js) scans adjacent bytes including data. [slp_logic](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/bridge.c) counts calls only when enabled with an installed slot. The UI starts enabled and retains counts across toggles. Reset after setting each mode. Even positive totals cannot identify individual keys.

[RomLab.same_observation](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/tests/RomLabLogic.lean) uses equal post-fetch PC and ticks. AND 255 and XOR 0 both return the input yet differ in their modeled H flag. The Python check derives byte plans from truth tables alone. It cannot establish IR provenance or completeness, flag handling, Wasm generation, runtime parity, compatibility, speed or adoption. The separate model is outside the main proof audit.

## Local results and decision to defer browser adoption

- Python 3.14.4 with only PATH and LANG supplied. Twice ran the guide's Bash block in fresh shells. Three synthetic records gave 768 byte cases, simplifiable keys 255 and 256, unknown hits and exit 0. Changing XOR 1 to identity twice gave exit 1 naming key 257 and expected plan d.
- Generated the full 768-key JSON in memory with five explicit exceptional plans. The filter accepted 28,745 compact bytes and the same array padded to 65,536 bytes. Across 196,608 byte cases the simplifiable keys were 0, 255, 256, 512 and 767. Empty input array gave zero candidates. All 18 negative controls exited 1, including 65,537 bytes, malformed input, duplicate fields or keys, invalid ranges, wrong types and inconsistent plans. These are synthetic fixtures, independent of the browser emitter.
- Modeled the [Firefox test](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/test.py) audio comparison independently in Python. Over 240 synthetic steps, two empty streams and two equal streams with one two-byte buffer each both passed. Swapping those bytes on one side or omitting that buffer failed. This shows a measurement gap even if every pair compares equal. The test prints header info and final enabled hits and reductions. It neither requires any audio bytes nor reports network attempts.
- The hypothesis that the current printed report alone suffices for offline A/B evaluation fails on inspection. Browser behavior remains unmeasured. Require two clean starts with no edits, zero external attempts, zero disabled hits, positive enabled reductions and matching pixels and emitted audio across 240 paired steps per header, with nonzero total audio bytes. Defer on any missing observation or failure. No human trial or demand measurement took place.

**Product recommendation for coordination with web/rom-lab.** Add a local per-header comparison report to the existing replay test with paired step count, off/on hits and reductions, pixel and audio mismatch counts, total emitted audio bytes per side and page-originated external request attempts. Include an all-empty audio control that must report insufficient evidence. Omit filenames, ROM data and request URLs. This needs instrumentation only, with no new transform requested.

## Prior milestone retained

2026-12-15 · [Wasm guide](wasm-evaluation.ja.md) · [Demo](wasm-evaluation.sh). Source baseline `784b88f62677aefb2ccca823452aebaaa178a780`, first guide and script `9df6d4303316b04d4129bfb34c39ff949fd2d12b`. Corrected that distinction in the quickstart.

[wasm-tools](https://github.com/bytecodealliance/wasm-tools/blob/main/README.md) checks module validity under selected features. [Wasmtime invocation](https://docs.wasmtime.dev/cli-options.html) observes an export and [Binaryen fuzzing](https://github.com/WebAssembly/binaryen/wiki/Fuzzing) compares executions. The local selector also checks spare VM fuel. The same valid 34 bytes returning zero preserve three spare steps at fuel 4, while fuel 5 restores the original request with fuel 8. Size, [permitted padding](https://www.w3.org/TR/wasm-core-1/#integers) and truncation cover other boundaries.

Previously both guide blocks passed and two mutated controls failed as expected. This cycle `bash -n marketing/wasm-evaluation.sh` and `bash marketing/wasm-evaluation.sh` exited 0 again, all six rows matched under Lean 4.36.0 and Node.js v26.13.1 despite sandbox stream warnings. The demo depends on local source order and fixture formatting. Normal-import product integration remains pending. No external tool comparison was executed, no full verification gate was run and no general Wasm or launcher guarantee follows.
