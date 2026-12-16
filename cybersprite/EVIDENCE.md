# Cross check SuperTuxKart frame times against profiler totals and slow counts

2026-12-16 · [Game Bench](bench/README.md) · [Parser](bench/supertuxkart.py)
· [Synthetic input](bench/supertuxkart-synthetic.json) · [Tests](smoke.py)

**Shared result.** The third offline game adapter returned
`sloprove-bench-v1`, `supertuxkart-frames-v1`, `reference`,
`fixture`, `correct=null`, `comparable=false` and empty metrics.
The synthetic CPU diagnostics gave 100 positive frames, 1,701 ms total,
two slow frames at 60 FPS, p99 of 33,000 µs and maximum of 100,000 µs.
Deleting the final row returned `failed/null` without diagnostics.
No SuperTuxKart executable on PATH. Native execution is `skipped/null`.

Reviewed the preliminary comparison and published handoffs. Independently
checked both primary works before editing.

- [SuperTuxKart 1.5 profiler, lines 535–599 and 631–720](https://raw.githubusercontent.com/supertuxkart/stk-code/1.5/src/utils/profiler.cpp)
  uses thread zero's first marker in integer microseconds.
  `computeStableFPS()` counts positive samples but adds every duration
  to the total. Require one leading zero and reject negative or later
  zero frame times. Cross-check the separate report's count, truncated
  milliseconds and slow count at 60 FPS. The native threshold is strictly
  above integer `1000000 / 60`. Both files use the same ring buffer.
- [NumPy 2.5 quantile, Notes](https://numpy.org/doc/stable/reference/generated/numpy.quantile.html)
  defines discontinuous `inverted_cdf` with `m=0` and a jump on fractional
  indices. Use one-based rank `ceil(99n/100)` with integer arithmetic.
  Default linear interpolation could return an unobserved duration.
  Native stable FPS uses time spent and time waited beyond thresholds.
  Reject reconstructing p99 from these scores. Neither method establishes
  repeatability or presentation timing.

```sh
python3 -B cybersprite/bench/supertuxkart.py < cybersprite/bench/supertuxkart-synthetic.json
printf '%s' '{"source":"unavailable"}' | python3 -B cybersprite/bench/supertuxkart.py
python3 -B cybersprite/smoke.py SuperTuxKartChecks ReplayChecks StockfishChecks
python3 -B cybersprite/smoke.py
```

Both examples exited 0 on Python 3.14.4. All 21 benchmark tests and
94 lane tests passed. All 102 single-line deletions and 102 duplications
failed. Changing two 16 ms frames to 17 and 15 ms preserved both totals
but failed the slow count. Changing 33 and 100 ms to 32 and 101 ms
preserved all three checks and changed p99 to 32 ms. Aggregate agreement
cannot authenticate the sample. Limits of 1,048,576 input bytes,
59,999 data rows including zero and 2,147,483,647 µs total passed at
equality and failed one unit over.

Synthetic two-marker format only. No game run, simulation check, measured
score, Lean proof, L0–L4 transform or cost comparison. Keep SuperTuxKart
entirely out of tuning. Freeze parameters before unseen inputs and targets.
Require supervisor verification of captures, coverage and settings.
Repository verification remains external.

**Handoff.** The published Marketing LLVM fixture separates comparability
from correctness. Product can exercise its importer with the two commands
above and a deleted last CPU row. Preserve unknown correctness in all
three cases, display diagnostics only for the fixture and exclude every
case from measured rankings. No sibling implementation assumed.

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
