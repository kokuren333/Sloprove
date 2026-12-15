# Audit RV64 rolling preferences and SRAM costs across reset

2026-12-15 · Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md)
and [RV64 contract](../spec/RecompileRV64.md). Independently checked
both primary sources before editing the [retention audit](rv64/README.md#check-per-job-retention-and-reset).

- [SQLite sqlite3_stmt_status](https://www.sqlite.org/c3ref/stmt_status.html)
  returns the current value before clearing a requested counter.
  [RUN and MEMUSED](https://www.sqlite.org/c3ref/c_stmtstatus_counter.html)
  distinguish a first step per execution cycle from an approximate
  heap size that ignores reset. Record both prior preference bytes
  before clearing them. Keep the SRAM reservation through reset.
  VM operation counters cannot price the RV64 path.
- [PostgreSQL 18 §F.32.1 and §F.32.4](https://www.postgresql.org/docs/18/pgstatstatements.html)
  count successful phases separately. Failed execution can leave
  only a plan counted, and cached execution can skip planning.
  Planning statistics can add overhead. Loaded shared storage scales
  with the entry limit even when tracking is off. Check selection,
  reuse and publication separately, including discarded attempts
  and recovery. Compare both monitor loads. Only the separately mapped
  monitor buffer and its placement gap disappear in our off fixture.

Keep two one-byte preferences across invocations. Discard window state
on every entry. The trial chooses from the previous strides, rolls
when cold and switches one invocation after the reversal. Rejected a
shared preference and restarting the cost comparison after the switch.
Even uniform fixed baselines miss the first prefix winner. Rolling A
and recounting B costs 92 with monitoring off. Both uniform policies cost 96.

## Local checks and limits

- `python3 -B cybersprite/smoke.py RollingMCUChecks RollingRetentionChecks`
  passed 17 tests. `python3 -B cybersprite/smoke.py` passed all 61.
  The linked sample pipeline exited 0. The local Lean probe emitted
  `930570003325b500` and `13257500`. Each run checked 60 publications
  over ten invocations within 512 predicate calls. On invocation 3
  the trial discarded a one and published zero once for A's first
  append. Reset on invocation 9 cleared
  `[2,1]`. The two replayed invocations reproduced the first two logs
  of window operations. Swapped preferences, early selection, stale
  reset state, missing recovery or reset charges, duplicate effects
  and restarted totals failed.
- The padded ELF reserved 144 flash bytes. Adding two preference bytes
  raised SRAM to 370 bytes with monitoring off. A two-byte gap and
  32-byte monitor raised that to 404. Budgets of 369 and 403 respectively
  failed. A supplied peak of 405 exceeded the monitored budget of 404.
  The sample peak is unknown.

| Policy for A then B | Predicate instructions | Assigned total off | Assigned total on |
| --- | ---: | ---: | ---: |
| Full full | 480 | 853 | 913 |
| Full rolling | 352 | 861 | 921 |
| Rolling full | 356 | 857 | 917 |
| Rolling rolling | 228 | 865 | 925 |
| Trial | 326 | 863 | 923 |

**The trial lost ten assigned instructions to full recount in both modes.**
With monitoring off it cost 82 versus 84 on invocation eight alone,
yet trailed 692 to 684 cumulatively. Fixed FF and FR tied there.
Trial overhead was 12 startup, 60 dispatch, 60 checking, 20 selection, 138 reuse,
4 recovery, 3 reset and 240 other. Monitoring added 60. These are
assigned costs on a shared layout. No guest execution, peak measurement,
timing, model run or net advantage. Lean covers restricted threshold
semantics. Trace provenance, policy, recovery and memory bounds remain
outside the proof. Full verification and commits are external.

**Runtime handoff.** Supplied evidence at `1a7932b` reports per-job
learning. Its precise rule and trace were unavailable here. The stride
rule is a proposed fixture. Export the actual decision table, reset
boundary, per-job bytes, linked reservations and cumulative instruction
counters through shutdown for all four fixed assignments and trial.
Include both monitor modes and the stale A retry. Check agreement before
using this profile for guest results. No new transform required.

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
