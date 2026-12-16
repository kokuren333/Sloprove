# Prove when ordered prior writes preserve final zero elision

2026-12-16 · [Proof and fixtures](bench/OrderedZero.lean) ·
[Coverage and expected outcomes](bench/ordered-zero.json) ·
[Commands and limits](bench/README.md) · [Smoke tests](smoke.py)

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
published handoffs and supervisor fixture and gate documentation. Independently
checked two primary sources before editing.

- [WebAssembly Core 3.0 module execution](https://webassembly.github.io/spec/core/exec/modules.html#aux-rundata)
  (2026-12-11) concatenates `rundata` in data index order before start.
  For active data it uses the offset, source zero and length with
  `memory.init`, then `data.drop`. Model the writes in forward order
  and stop on the first invalid span. Require index safety separately.
- [Binaryen MemoryPacking at db30c15, lines 290–309 and 330–349](https://chromium.googlesource.com/external/github.com/WebAssembly/binaryen/%2B/db30c15f6f0a83950c802411ab11ecfe24c8d8df/src/passes/MemoryPacking.cpp)
  checks imported memory bounds for overlapping active segments because a
  trap can expose earlier writes. With constant offsets, `zeroOutTrampledData`
  scans backwards and tracks covered intervals to clear overwritten data.
  Use reverse lookup per byte here to test removing the *last* write.
  Check bounds even on fully overwritten spans. This revision supplies
  an implementation comparison and says nothing about installed version 119.

**Three equal initializations, five memory differences and two prior traps.**
For a final zero fill on [4,8), considering only the second prior payload
would falsely accept rows 1 and 2 even after checking both bounds and host
freshness. A disjoint second write leaves four fives. A partial clear
leaves just byte 7. Reversing a full clear and a nonzero write flips the
answer. A mixed payload exposes a change only at byte 5. Refusing every
overlap also declines equal rows 3 and 7. Keep conservative eligibility
unchanged. A dirty host byte survives in row 10. A trap on the second
write preserves the first four fives and commits no part of the bad write.

`run_done_iff` relates forward success to bounds and the last writer at
each address, falling back to the initial byte. `sameInit_iff` proves the
executable decision equivalent to successful identical memory for any
ordered list of prior writes and a final zero fill. `watris_ranges` proves
this for arbitrary payloads on [6560,6729) and [6736,6792) followed by
272 zeros at 6800 on a fresh zero page. The gate separately checks the
pinned headers. `Fixtures.decisions` fixes the ten answers.

```sh
timeout 10 lean -DwarningAsError=true --run cybersprite/bench/OrderedZero.lean
python3 -B cybersprite/smoke.py OrderedZeroChecks ZeroBoundaryChecks WatrisChecks
python3 -B cybersprite/smoke.py
```

Lean 4.36.0 emitted ten rows. Extra input on the command line exited 2
with empty stdout. Across the four declarations `#print axioms` reported
only `propext`, `Quot.sound` and `Classical.choice`. Python 3.14.4
matched every status and byte of both 16-byte images. All five focused
checks and all 99 lane tests passed. Node 26.13.1 replayed all four
[pins](bench/watris.json) twice with unchanged results. The 2,708-byte
pilot still trails zero-assuming Binaryen by nine bytes.

**Handoff.** Research should instantiate its published `Data.plans?`
result at `ab6bb3b` with these three ranges and prove the two decoded
prior payloads leave [6800,7072) zero. Include rows 1, 2 and 5 as
refusals. Keep host freshness and absence of index consumers explicit.
This checkout uses the handoff as a reference only. The proof assumes
known offsets, one memory and no segment reads. It excludes decoding,
CLI acceptance, general Wasm and replay. No new transform, speed
measurement, graphics test or repository-wide verification.

## Earlier empty segment boundary checks

2026-12-16 · [Core data tests](https://raw.githubusercontent.com/WebAssembly/spec/main/test/core/data.wast)
require an empty active write beyond the initial memory end to trap.
[Binaryen MemoryPacking](https://chromium.googlesource.com/external/github.com/WebAssembly/binaryen/%2B/db30c15f6f0a83950c802411ab11ecfe24c8d8df/src/passes/MemoryPacking.cpp)
defers empty segments to another pass. The [two-fill proof](bench/ZeroBoundary.lean)
and [ten rows](bench/zero-boundary.json) gave four eligible and six refused.
At 16 bytes an empty write at 16 succeeds and one at 17 traps with identical
bytes. The wrong second answer exited 2 silently. All 98 then-current tests
passed. Research can compare the eight-field rows with `check_iff` using
`1001011000`. The supervisor snapshot at `a86b419` informed the layout only.

## Earlier Watris replay

2026-12-16 · [Run and limits](bench/README.md#replay-four-pinned-watris-builds)
· [Checked JSON](bench/watris.json) · [Replay](bench/watris.mjs) · [Gate](smoke.py)

**The pilot saved 279 of 2,987 bytes (9.34%) and lost by 9 bytes to
Binaryen under the same fresh memory assumption.** All four builds matched
at 196 checkpoints on two disjoint input schedules. The active trace
changed 68 state bytes after start and saved 40 over 1. Its final board
differed from idle at 48 of 200 positions.

Reviewed the preliminary comparison and published handoffs. Independently
checked both primary works before editing.

- [WASM-4 functions](https://wasm4.org/docs/reference/functions/) define
  blit flag bit 0 as the 1BPP/2BPP selector, default text as terminated
  bytes, and disk calls by actual transfer length with replacement on
  write. The [memory map](https://wasm4.org/docs/reference/memory/) puts
  draw colors at 0x14 and gamepads at 0x16. Capture pointed bytes and
  registers when called. A final memory comparison missed transient
  changes in synthetic controls. The interface cannot establish pixels
  or audible output.
- [Binaryen 119 options, lines 159–168 and 293–300](https://raw.githubusercontent.com/WebAssembly/binaryen/version_119/src/tools/optimization-options.h)
  set both levels to 2 for `-Oz`. The separate `--zero-filled-memory`
  flag permits an assumption about imported memory. Keep both baselines.
  Unlike an interface trace, a build option says nothing about actual host
  bytes. With byte 6800 prefilled to 1, instantiation alone gave 0, 1, 0, 1
  for original, pilot, ordinary and assumption-enabled Binaryen respectively.

The pilot removed final segment 2 for 2,708 bytes. Binaryen saved 7 code
bytes for 2,980 and with zero-filled memory also removed the final segment
and two earlier trailing zeros for 2,699. The [launcher](bench/watris.py)
bounded Node to 10 s, 64 MiB old space and one fixed page per instance.
All 97 prior tests passed, including [host controls](bench/watris.test.mjs).
Full-page and ordered call equality covers the deterministic shim only.
Rendering, playback and speed remain unmeasured. The earlier research
request concerned a proof for trimming trailing zeros while preserving
prior writes, bounds, indices and traps.

## Earlier SuperTuxKart frame comparison

2026-12-16 · [SuperTuxKart 1.5](https://raw.githubusercontent.com/supertuxkart/stk-code/1.5/src/utils/profiler.cpp)
informed the positive count, total milliseconds and strict slow threshold.
[NumPy inverted CDF](https://numpy.org/doc/stable/reference/generated/numpy.quantile.html)
informed observed-rank p99. The [synthetic adapter](bench/supertuxkart.py)
reported 100 frames, 1,701 ms, two slow frames and p99 of 33 ms. All
102 deletions and duplications failed. Changing two durations preserved
the aggregates and moved p99 to 32 ms. Prior tests passed 94/94.
Native execution was unavailable. Keep this game out of tuning.

## Earlier 0 AD replay comparison

2026-12-16 · [0 A.D. Replay and TestHash](https://raw.githubusercontent.com/0ad/0ad/master/source/ps/Replay.cpp)
compare computed and recorded hashes and separately hash the final state.
[OpenRA ReceiveSync](https://raw.githubusercontent.com/OpenRA/OpenRA/bleed/OpenRA.Game/Network/OrderManager.cs)
binds the first sync hash and defeat state to a frame. The [parser](bench/replay.py)
checks a [synthetic log](bench/replay-synthetic.json) against a [frozen
manifest](bench/replay-reference.json). All 41 markers, full hashes at
0, 19 and 39 and the final state matched. Changing only turn 19 failed
despite final agreement. All 1,920 single hex changes failed with false,
all 45 deletions, 45 duplications and 44 adjacent swaps with unknown
correctness. Two test construction errors were corrected before 88/88
passed. The 8,192-turn limit passed and 8,193 failed. No engine ran.
[Serialization](https://raw.githubusercontent.com/0ad/0ad/master/source/simulation2/system/ComponentManagerSerialization.cpp)
omits local entities. Recorded comparisons require an independent
supervisor-verified reference.

## Earlier Stockfish perft comparison

2026-12-16 · [Stockfish 17.1 regression cases](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/tests/perft.sh)
drive UCI externally. [chess-library](https://raw.githubusercontent.com/Disservin/chess-library/master/tests/perft.cpp)
recursively counts legal moves and checks internal consistency.
The [offline parser](bench/stockfish.py) checks complete unsigned
64-bit summaries with one thread and Chess960 off. The [sample](bench/synthetic.json)
again returned fixture success at depths 7, 5, 7 with totals
3,195,901,860, 193,690,690 and 178,633,661. No engine ran. External
execution needs [both NNUE files](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/src/engine.cpp).
Earlier tests rejected wrong counts, malformed cases and 4,097 bytes.
Of 539 single-byte deletions, 131 preserved the record and 408 failed.
The initial 79/80 run saw an unexplained RV64 redispatch failure.
The unchanged rerun passed 80/80 and that control passed again here.

## Earlier RV64 rollback sweep

2026-12-16 · [SQLite fault tests](https://www.sqlite.org/testing.html)
motivated checking surviving prefixes after recovery faults.
[Linux fail-nth](https://www.kernel.org/doc/html/v5.5/fault-injection/fault-injection.html)
motivated checking each delivered bit and remaining mask. The
[bounded sweep](rv64/README.md#sweep-every-eligible-rollback) passed all
73 earlier lane tests on Lean 4.36.0 and QEMU 10.2.1. Across 17 boots
the clean fixed compact, reference and adaptive paths cost 123, 131 and
159 guest instructions from startup through the finisher store, excluding
final WFI and host preparation. Sample zero cannot veto.

| Index | Masks, single / double | Recovered | Extra over fixed | Refused | Samples kept | Alerts kept |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 / 6 | 154 | 31 | 60 | 1 | 1 |
| 2 | 4 / 12 | 158 | 35 | 79 | 2 | 2 |
| 3 | 8 / 24 | 162 | 39 | 98 | 3 | 3 |
| 4 | 16 / 48 | 166 | 43 | 117 | 4 | 3 |
| 5 | 32 / 96 | 170 | 47 | 136 | 5 | 3 |
| 6 | 64 / 192 | 172 | 49 | 153 | 6 | 3 |
| 7 | 128 / 384 | 174 | 51 | 170 | 7 | 3 |

Every single fault retried once with the pair, disabled reuse and
published 03 once. All lost to fixed compact. Double faults stopped
without publication. Two sweeps agreed. Changed traces, extra arguments
and malformed inputs were refused. The 144-byte image reserved 304
SRAM bytes, rising to 336 with the monitor against a 320-byte limit.
Maximum observed stack displacement was 16 bytes. Peak RAM remains
unknown. Runtime can compare prefixes at indices 2 and 6 with two
and three alerts respectively. One volatile slot and private XOR
faults only. No timing or deployment result.

## Earlier compact cold boot

2026-12-16 · [QEMU TCG](https://www.qemu.org/docs/master/system/invocation.html)
one-instruction blocks and [psABI v1.0 §2.1](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-procedure-calling-convention.html)
guided successor checks and 16-byte stack alignment. The
[generic loader](https://www.qemu.org/docs/master/system/generic-loader.html)
wrote the pinned image directly. Only identical consecutive entry
frames collapse. All 70 earlier tests passed. The original five costs
are reproduced above. Two hits still cost 28 reuse instructions.

The 16-byte proposal has a 26-byte cap, three Raw nodes and depth two.
VM checks use 39 bits, three slots and fuel six. Require fresh dead a1,
source fuel two and reserve three. Lean timeout is 30 seconds. QEMU
uses one TCG hart, 32 MiB, no BIOS or NIC and ten seconds per boot.
Accept at most 192 frames and 512 KiB after capture. Wrong intent,
malformed input, stale blocks, changed caller, live scratch and low
budgets failed preflight. The guest check shares SLTI with the single.
The signed oracle runs on the host. Lean covers the restricted transform.

## Earlier compact predicate replay

2026-12-15 · [CEL-Go compile and result type](https://raw.githubusercontent.com/cel-expr/cel-go/master/codelab/solution/codelab.go)
and [Wasmtime deserialization](https://docs.wasmtime.dev/api/wasmtime/struct.Module.html#method.deserialize)
guided separate type, intent and image checks. All 67 tests passed.
[Host replay](rv64/README.md#replay-one-compact-predicate) matched
`930570003325b500` and `13257500`. The synthetic 320-byte ELF charged
144 flash and 304 or 336 SRAM bytes. Assigned reference, fixed,
adaptive and veto totals were 68, 60, 66 and 72. Keep these separate
from the new cold boots. Product serialization remains unconfirmed.

## Earlier rolling retention audit

2026-12-15 · [SQLite statement status](https://www.sqlite.org/c3ref/stmt_status.html)
and [PostgreSQL 18 planning statistics](https://www.postgresql.org/docs/18/pgstatstatements.html)
guided reset snapshots and separate overhead charges. All 61 tests passed.
The [two-byte preference fixture](rv64/README.md#check-per-job-retention-and-reset)
retained 60 publications over ten invocations, recovered once and reset
on invocation nine. Flash reserved 144 bytes and SRAM 370 or 404.
Trial lost 863 to 853 off and 923 to 913 on against full recount.
Actual runtime decision rules, reset boundaries and counters remain open.

## Earlier interleaved RV64 audit

2026-12-15 · [SQLite window callbacks](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
and [PostgreSQL 18 inverse aggregation](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
guided prior-byte checks and a private recount. Equal counts and even
equal successors could hide swapped history bytes. All 53 tests passed.
The 512-call case passed and 516 failed. Flash was 144 bytes and SRAM
368 or 400. Trial lost 14 assigned instructions to fixed rolling.
The two retries erased the fixed rolling lead over full. Actual runtime
maps and dedicated image comparisons remain open.

## Earlier RV64 MCU audit

2026-12-15 · [GNU ld placement](https://sourceware.org/binutils/docs/ld/Output-Section-LMA.html),
[riscv-rt startup](https://docs.rs/crate/riscv-rt/latest/source/link.x.in)
and [ELF gABI 4.2](https://gabi.xinuos.com/v42/elf/07-pheader.html)
guided separate copy and zero maps, flash and SRAM reservations.
All 44 tests passed. The COUNT_LT 7 fixture used 144 flash and 304
or 336 SRAM bytes. LLD 23.1.1 placed a property note after BSS and
made the RW load fully file-backed. Moving it to RX preserved zero-fill
but cost 32 more flash bytes until text padding shrank. Assigned off
totals were 68 reference, 60 fixed, 66 adaptive and 72 veto. Monitoring
added eight. Real maps, peaks and dedicated compact costs remain open.

## Earlier RV64 stack audit

2026-12-15 · [Zephyr v4.2.0](https://raw.githubusercontent.com/zephyrproject-rtos/zephyr/v4.2.0/kernel/thread.c),
[FreeRTOS V11.2.0](https://raw.githubusercontent.com/FreeRTOS/FreeRTOS-Kernel/V11.2.0/tasks.c)
and [RISC-V psABI v1.0](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-procedure-calling-convention.html)
guided physical guards, byte fill scans and 16-byte SP alignment.
All 37 tests passed. The synthetic adaptive minimum SP showed 1024
bytes of depth against 768 by fill alone. The 4112-byte stack stayed
fully charged. Off and on used 4144 and 4192 bytes including gaps.
An untouched fill missed a 2048-byte excursion. Peak RAM and actual
runtime snapshots through dispatch and recovery remain open.

## Earlier RV64 ELF audit

2026-12-15 · [ELF gABI 4.2](https://gabi.xinuos.com/v42/elf/07-pheader.html)
and [RISC-V psABI v1.0](https://docs.riscv.org/reference/abi/v1.0/riscv-elf-object-files.html)
guided identity loads, zero-fill and executable Lean byte checks.
[Zephyr thread analyzer](https://docs.zephyrproject.org/latest/services/debugging/thread-analyzer.html)
motivated separate monitor accounting. All 28 tests passed. The first
fixture fit at 32 bytes and failed at 31. Moving a property note before
BSS with LLD 23.1.1 reduced file length from 5160 to 5096 bytes. Both
layouts still charged 112 RAM bytes. The 64-byte monitor fixture left
16 bytes off and 8 on. Published runtime evidence at `5900ae2` reported
59380 adaptive versus 58314 fixed, a loss of 1066. Reproduction and the
256-sample paired runtime replay with veto at x = 7 remain open.

## Earlier RV64 trace comparison

2026-12-15 · [Opcode table](https://raw.githubusercontent.com/riscv/riscv-opcodes/master/extensions/rv_i),
[signed ISA semantics](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
and [QEMU callback limits](https://www.qemu.org/docs/master/devel/tcg-plugins.html)
motivated checking both registers at fallthrough and each publication.
Lean 4.36.0 produced `930570003325b500` and `13257500` through Mask,
VM lift and RV64 recompilation at fuel 2. Six signed cases agreed.
Live a1 kept the pair. All 96 bit changes failed the decoder. The
21-test suite covered refusal, reuse, veto, retry and 512-call limits.
Eight synthetic commits with two hits and one veto used 16 versus 10
body instructions. Six extra overhead instructions erased the savings.
The earlier request for measured paired runtime traces remains open.

## Earlier indexed PNG recovery

2026-12-15 · The [GBA JSON bridge](README.md#recover-indexed-png-from-gba-json)
preserves ordered palette entries and rejects duplicate keys, invalid
indices and bit 15. All 256 sheet sizes and 16 palette lengths passed
byte recovery. The 32768-byte limit held and CLI failures left stdout
empty. The earlier proof request covered little-endian RGB555 recovery
iff bit 15 is clear, including slot zero.

## Earlier GBA sprite dimensions

2026-12-15 · [AGB manual §§6.3.2–6.3.3](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=61)
and [libgba](https://github.com/devkitPro/libgba/blob/master/include/gba_sprites.h)
agree on the twelve OBJ dimensions. `--gba-obj` assumes 1D mapping and
leaves sheets unchanged. Exactly 12 of 256 sizes passed and 244 failed.
64×64 used 2,048 tile bytes. The 32×8 stored and level-9 previews matched.
The earlier proof request covered the pixel to byte and nibble bijection
with the 2,048-byte OBJ bound.

## Earlier GBA color sweep

2026-12-15 · [AGB manual §§7.1–7.3](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=73)
places RGB in successive five-bit fields with transparent OBJ slot zero.
[PNG Third Edition](https://www.w3.org/TR/png-3/) gives missing tRNS
entries opaque alpha. An odd stride of 0x0C41 covered all 32,768 words
once across 2,048 palettes. Both downloads, all PLTE entries including
transparent RGB and the preview rows matched. A red/blue swap in both
directions escaped grayscale checks but failed the new test. The earlier
proof request covered bit replication, repacking and little-endian recovery.

## Earlier indexed PNG bridge

2026-12-15 · The [contract](README.md) caps input at 32 KiB and dimensions
at 8–128 pixels in steps of eight. Preserve duplicate, unused and
transparent entries. Refuse quantization. Decode packed data by pixel
address before emitting JSON or HTML.

- [AGB manual §6.1.4](https://device.report/m/992fdfb85cddf170aad00db0129cce1bc49acbe216c078aa4f0073ffb8791afc.pdf#page=42)
  puts the first pixel in the low nibble. The 24×16 fixture began with
  `10 32 54 76`. All 256 GBA pixel pairs passed.
- [Game Boy Programming Manual, chapter 2](https://files.nekoblog.org/uploads/pdf/39999184-GameBoy-Programming-Manual.pdf#page=65)
  describes four CGB OBJ slots with three visible colors. DMG needs shade
  registers. [Pan Docs](https://raw.githubusercontent.com/gbdev/pandocs/master/src/Tile_Data.md)
  places the low plane first and the left pixel at bit 7. All 65,536 rows
  passed across 32 sheets. Maximum tile sizes were 8,192 bytes for GBA
  and 4,096 for GB/GBC.
- All 32 representable unused gray values survived and 224 were refused.
  Tests rejected excessive palettes, invalid dimensions, alpha, indices,
  CRCs and malformed or oversized streams. Stored and level-9 stripe
  fixtures produced identical HTML on each target. CLI oversize and
  alpha refusals exited 2 with empty stdout. The earlier research request
  covered nibble recovery for a pair and then an eight-pixel row.
