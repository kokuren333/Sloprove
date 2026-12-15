# Check interleaved RV64 rolling alert recovery and MCU memory budgets

2026-12-15 · Reviewed the preliminary comparison, [research notes](../spec/RecompileResearch.md)
and [RV64 contract](../spec/RecompileRV64.md). Checked both primary
sources before editing the [ROLL 8 audit](rv64/README.md#audit-two-interleaved-roll-8-jobs).

- [SQLite §5](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  gives the departing row to `xInverse`. Its `sumint` example removes
  4 before adding 8, changing 12 to 16. `xValue` preserves the context.
  Here each job must retain the order itself. Check the oldest bit
  first and preserve a separate position and history for each job.
- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  requires exact state reconstruction. A null inverse result makes the
  executor recompute the frame. Its floating point example loses a
  unit after subtracting a large value. Our bits are exact integers,
  but stale state can still invalidate the operation. Require a private
  recount from the pinned window on veto, then a single publication.
  Neither source supplies an MCU allocation bound or a recovery proof.

Rejected validation by count alone. A and B both seed at one, with
history bytes 1 and 2. Swapping them and appending 7 gave wrong staged
counts 1 and 0. The two private recounts published 0 and 1. With two
sevens both stages already gave the correct byte and count of zero.
Even checking the successor byte missed that swap. Checking the prior
byte caught both stale inputs in both cases.

## Local checks and limits

- `python3 -B cybersprite/smoke.py RollingMCUChecks` passed 9 tests.
  `python3 -B cybersprite/smoke.py` passed all 53. The sample pipeline
  in the linked instructions exited 0. The Lean probe produced
  `930570003325b500` and `13257500`. The audit checked both linked
  blocks and replayed signed single calls at fresh boundaries. It
  refused live scratch, low fuel, malformed and stale words, reordered
  bits, altered retry inputs, duplicate effects and omitted costs.
  The 512-call full run passed. A 516-call recovery path failed.
- The fixture charged 144 flash bytes. SRAM included 16 initialized,
  8 for both slots, 8 for staging, 16 other, 256 physical stack and
  64 for both signed input buffers. Monitoring added 32. Off failed
  at 367 and fit at 368. On failed at 399 and fit at 400. A supplied
  peak of 401 vetoed admission at 400. Eight bytes of extra window
  allocation and an eight-byte gap raised monitored SRAM to 416.
- All ten mixed-stride runs published A `[1,0,1,2]` and B `[1,1,0,1]`.
  The trial bypassed one slide on A. Totals include assigned startup,
  dispatch, checking, recovery, reuse, monitoring and remaining work.

| Synthetic policy | Predicate instructions | Total off | Total on |
| --- | ---: | ---: | ---: |
| Fixed full | 64 | 124 | 132 |
| Fixed rolling | 24 | 100 | 108 |
| Trial | 30 | 114 | 122 |
| Fixed rolling with swap | 40 | 124 | 132 |
| Trial with swap | 46 | 138 | 146 |

**The trial lost 14 instructions to the best fixed option in both
conditions.** Recovery erased the fixed rolling lead over full. These
are accounting fixtures in a shared padded image. No guest boot,
measured instruction totals, peak RAM, timing, model trial or net
advantage. Lean covers the restricted block contract. The replay,
allocation map and trace provenance remain outside that proof. Full
repository verification and commits are external.

**Runtime handoff.** The supplied runtime evidence at `42a3279` describes
bit zero as oldest. Its checkout was unavailable here. Export the
[run records](rv64/README.md#run-records) from the two alternating jobs,
including the prior byte before either shift, both private completions,
publication producer, physical buffers and cold through shutdown
counters. Compare both strides with matching fixed rolling faults
and a cache-free full run. Repeat on dedicated images to price the
storage saved by dropping recovery. No new transform required.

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
