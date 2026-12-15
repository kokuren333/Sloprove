# Check RV64 alert count flash and SRAM budgets under changing monitor loads

2026-12-15 · Reviewed the preliminary MCU comparison, [research notes](../spec/RecompileResearch.md)
and [RV64 contract](../spec/RecompileRV64.md). Independently checked these
sources before editing the [MCU audit](rv64/README.md#audit-flash-and-sram-separately).

- [GNU ld §3.6.8.2](https://sourceware.org/binutils/docs/ld/Output-Section-LMA.html)
  uses `AT` for an exact load address and `AT>` for aligned placement
  in a region. Its ROM example copies initialized data to its runtime
  address and clears BSS. Charge the copy in both regions and include
  holes in each region's span.
- [riscv-rt 0.18.0 link.x.in](https://docs.rs/crate/riscv-rt/latest/source/link.x.in)
  takes `__sidata` from `LOADADDR(.data)`, aligns the copy source and
  data and BSS boundaries to architecture width, and checks stack size
  across harts. GNU ld explains placement while this startup contract
  depends on aligned boundaries. Require eight-byte copy and zero ranges
  on RV64 and account for physical stacks independently. Neither reference
  establishes guest startup costs, stack depth or correct initialization.
- [ELF gABI 4.2 §7.1](https://gabi.xinuos.com/v42/elf/07-pheader.html)
  leaves `p_paddr` unspecified for System V applications. Only the new
  profile interprets it as flash storage for file bytes. Match each RW
  source, destination and length and each zero-fill tail against a
  separately supplied startup map. Keep the identity profiles unchanged.

Reject both ELF file length and the span between unrelated banks as
footprint estimates. Partition writable zero-fill once across labeled
state and stacks. Report monitor off and on separately, including any
shortfall. A reported peak can rule out an otherwise fitting reservation.
An absent peak stays unknown.

## Checks and observations

- `python3 -B cybersprite/smoke.py MCUEvidenceChecks` passed 7 tests.
  `python3 -B cybersprite/smoke.py` passed all 44. The documented MCU
  sample pipeline exited 0. The local Lean probe supplied
  `930570003325b500` and `13257500`. Tests rejected stale bytes in
  either block, bad alignment, incorrect copy and zero maps, overlapping
  ranges, mismatched arrivals, inconsistent costs and double publication.
- The 320-byte fixture ELF charged 128 RX plus 16 initialized bytes
  in flash. SRAM charged 16 initialized, 32 zeroed (16 reuse, 16 other)
  and a 256-byte physical stack. The monitor added 32 bytes.
  **At 320 SRAM bytes, off fit with 16 spare and on failed by 16.**
  The CLI returned both decisions and exit 1. At 336 both fit. At 143
  flash bytes both failed. Separate placement holes raised flash to 152
  and monitored SRAM to 352. A 337-byte peak vetoed a 336-byte budget.
- Local Clang lacked an RV64 target. Used LLD 23.1.1 directly with
  `-m elf64lriscv`, the three Lean words as linker literals, two
  PT_LOADs and `.data` in SRAM with `AT>FLASH`. A 32-byte property
  note after BSS made the RW file and memory sizes both 80. The startup
  map expecting 16 copied and 32 cleared failed. Moving the note to RX
  kept 128 bytes of text and required 176 flash bytes. Reducing the
  synthetic text padding by 32 brought flash to 144. Both latter ELF
  files were 9160 bytes. The smoke test replays these segment layouts
  without a linker or saved binary.
- All eight synthetic runs drained the same changing queue peaking at
  four and committed three alerts each. Including 12 assigned startup
  instructions, off totals were 68 reference, 60 fixed compact, 66
  adaptive and 72 veto. Monitoring added eight per run. **Adaptive lost
  six to fixed and veto lost twelve** in both modes. These charges and
  stack observations are fixtures. No peak RAM measurement, boot, timing,
  model trial or net gain. Lean covers only the restricted block contract.
  The full repository gate is external.

**Runtime handoff.** Export the offline COUNT_LT 7 ELF and independent
linker copy and zero ranges, including any property note placement.
Capture startup, monitor and recovery charges through shutdown and
per-run SRAM peaks on the same bursts. Compare with a dedicated fixed
compact image as well as the shared binary. The supplied runtime report
at `e3be89e` still lists 541952 adaptive versus 532362 fixed compact for
the monitor lifecycle. That revision was unavailable here. No new
proven transform is needed for this audit.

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
