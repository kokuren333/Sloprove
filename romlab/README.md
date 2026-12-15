# ROM Lab

A static GB/GBC experiment with an original playable cartridge. Build from
this directory with the repository Lean toolchain, Emscripten, Python 3 and Git.

```sh
git clone https://github.com/binji/binjgb.git /tmp/romlab-binjgb
git -C /tmp/romlab-binjgb checkout 666cb0c8cd52b9a34fcea8f4b3ff00f26dcba447
./build.sh /tmp/romlab-binjgb ../.lake/romlab
# Optional integration test with Python Playwright and Firefox installed
python3 test.py ../.lake/romlab/index.html
```

Open index.html directly or serve it as a single static file. Use arrows to
collect eight stars, or open an authorized homebrew cartridge. Z/X are B/A,
Shift/Enter are Select/Start. No networking or persistent saves. Reset discards
progress. Use trusted files only. The worker and header filters are not a
security audit. Power-of-two ROMs 32 KiB to 8 MiB, selected mapper IDs in
inspect(), no boot ROM. Header acceptance does not guarantee compatibility.

## What is replaced

[binjgb](https://github.com/binji/binjgb) supplies CPU dispatch, memory,
peripherals and display. The build injects a hook after fetching the operand
of E6, EE and F6. Unlike whole-program static translation such as
[N64Recomp](https://github.com/N64Recomp/N64Recomp), this experiment
needs no function boundaries. It scans adjacent bytes including data and
deduplicates by operation and immediate. Only actual CPU dispatch can invoke
a candidate. Missing entries use C. The baseline switch uses the same
modified core with the generated functions disabled.

The IR key is 256 times the operation index (AND, XOR, OR) plus the immediate.
Plans d/i/z/f mean direct, identity, zero and 255. The build evaluates the
Lean selector in tests/RomLabLogic.lean. Its theorems cover byte results and
modeled flags assuming the same post-fetch PC and ticks. This separate test
module is checked by build.sh, outside the main src/proofs audit. For every
candidate the worker tests the actual exported Wasm function on all 256
byte inputs before registration. Downloads contain only these functions
and their IR, not a complete game. No proof covers the JS emitter, C hooks,
timing, input, audio, mapping, speed or whole-program equivalence. Indirect
calls can cost more than the operations saved.

The Firefox test exercises a rejected checksum, all 768 operation/immediate
pairs, and compares every frame and emitted audio buffer over 240 input
steps per mode using the same original demo with GB and dual-mode headers.
This is differential testing, not evidence of broad game compatibility.
