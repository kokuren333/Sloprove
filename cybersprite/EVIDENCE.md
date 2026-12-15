# Measure compact RV64 predicate recovery and stack depth in QEMU

2026-12-16 · Reviewed the supplied preliminary comparison, lane reports,
[local research](../spec/RecompileResearch.md) and
[RV64 contract](../spec/RecompileRV64.md). Independently checked
these primary references before editing.

- [QEMU system invocation, TCG accelerator](https://www.qemu.org/docs/master/system/invocation.html)
  specifies that `one-insn-per-tb=on` puts one guest instruction in
  each translation block and slows emulation. Local 10.2.1 help
  describes `-d cpu` as the register state before block entry.
  Compare the successor PC and both registers at fallthrough. A
  dispatch alone gives no completion result. Across 30 exploratory
  boots only entry sometimes repeated. Collapse consecutive identical
  entry PC and integer register frames and report the repeat count.
- [RISC-V psABI v1.0 §2.1](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-procedure-calling-convention.html)
  requires downward stack growth and 128-bit alignment throughout
  standard procedure execution. QEMU gives samples while the ABI
  supplies the alignment criterion. Require 16-byte alignment from
  SP setup to shutdown. Neither source gives peak bytes touched.
  Reject adding an analyzer thread with its own stack to this comparison.
- [QEMU generic loader](https://www.qemu.org/docs/master/system/generic-loader.html)
  accepts up to eight bytes per data write, little-endian by default.
  A separate address with CPU number sets PC. Use those operations
  for the owned flat image and fixed data. The local Clang lacked
  an RV64 assembler target. Link two checked Lean slots into annotated
  caller words in memory and pin the whole image digest before each boot.

## Cold boot results

[Fixture and limits](rv64/README.md#boot-the-compact-predicate)

```sh
printf '%s' 'v1 i32->bool x<7' | python3 -B cybersprite/rv64/boot.py
python3 -B cybersprite/smoke.py PredicateChecks
python3 -B cybersprite/smoke.py
```

Sample exited 0. All nine focused and all 70 lane tests passed.
The 16-byte proposal has a 26-byte cap, three Raw nodes and depth
two. Lean uses six VM instructions, 39 bits, three slots and fuel
six under a 30 second timeout. Require dead a1, source fuel two
and reserve three. Wrong intent, malformed input, stale bytes,
changed caller, live scratch, insufficient fuel or reserve and
excess memory failed before execution. Trace controls caught wrong
registers, SP, missing successor and missing, extra or wrong output.

| Cold case | Block steps | Through shutdown store | Extra over fixed | UART bytes |
| --- | ---: | ---: | ---: | --- |
| Fixed single | 8 | 123 | 0 | 03 |
| Reference pair | 16 | 131 | 8 | 03 |
| Adaptive | 9 | 159 | 36 | 03 |
| Veto | 11 | 174 | 51 | 03 |
| Retry failed | 11 | 170 | — | none |

Fixed compact won. Two repeated inputs hit, yet reuse cost 28,
dispatch added seven and the first pair added one. Veto flipped
the last private zero to one and retried the same input with the
pair once. A second flip aborted before publication. The trace
covers startup, dispatch, reuse, checking and injection, retry,
accumulation, publication and shutdown up to the successor WFI.
Host preparation and final WFI execution are excluded.

The 144-byte executable has zero padding. Single and pair begin
at offsets 56 and 64. External data and alignment reserve 48 SRAM
bytes and stack reserves 256. Adding the monitor raises 304 to
336 and fails the unchanged 320-byte budget. All cases set SP
directly 16 bytes below top and kept it there. Peak RAM and proved
RAM bounds remain unknown. QEMU virt actually maps 32 MiB of RAM,
with one TCG hart, no BIOS or NIC, ten seconds per boot and trace
acceptance capped at 192 frames and 512 KiB after capture.

This is a fixed stream with reset s3 zero and a zero sentinel for
nonzero inputs. The guest check shares SLTI with the compact block.
The independent signed oracle and artifact admission run on the host.
Lean covers the restricted transform. No new proof, model, token
comparison, speed claim, physical MCU fit, persistent activation,
OS security result or deployment. Repository verification is external.

**Handoff.** Runtime should compare its published two-fault recovery
path with these final two attempts, each at index seven. Require
fallthrough (a0,a1) of (0,100) then (0,7), private bits (1,1)
and no new publication. Preserve any earlier committed prefix.
Measure that hook against fixed compact on changing windows before
promoting reuse. The sibling runtime is absent here. No new
transform requested.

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
