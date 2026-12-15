# Audit RV64 stack depth and RAM headroom under changing load

2026-12-15 · Reviewed the preliminary stack comparison, [research notes](../spec/RecompileResearch.md)
and [RV64 block contract](../spec/RecompileRV64.md). Independently checked
the following sources before editing the [offline audit](rv64/README.md#compare-stack-evidence-under-changing-load).

- [Zephyr v4.2.0 setup_thread_stack](https://raw.githubusercontent.com/zephyrproject-rtos/zephyr/v4.2.0/kernel/thread.c)
  lines 356–465 subtract reserved space, optionally fill the buffer with
  0xaa, place a four-byte sentinel at its low end and round up the offset
  for TLS and other top reservations. Separate physical space, low guard,
  usable bytes and excluded top space. Our fixture uses its own 0xa5 guard.
- [FreeRTOS Kernel V11.2.0 prvTaskCheckFreeStackSpace](https://raw.githubusercontent.com/FreeRTOS/FreeRTOS-Kernel/V11.2.0/tasks.c)
  lines 5800–5812 scan fill bytes opposite the growth direction and divide
  by sizeof(StackType_t). Zephyr describes placement while this helper
  measures a prefix and loses partial words. Bound the scan to the supplied
  buffer and retain single-byte precision. Neither detects every allocation.
- [RISC-V psABI v1.0 §2.1](https://docs.riscv.org/reference/abi/v1.0/riscv-cc-procedure-calling-convention.html)
  specifies downward growth and 128-bit stack alignment throughout standard
  procedures. Check the starting top and sampled minimum for 16-byte
  alignment. Samples cannot establish continuous alignment.

Keep the original ELF profile. The new profile checks disjoint linker
intervals against individual writable zero-fill ranges and external RAM.
Charge the entire span including guards and holes. Reject shrinking a
reservation from a single high-water number. Compare the deeper of the
fill scan and optional pointer observation while retaining both readings.

## Checks and results

- `python3 -B cybersprite/smoke.py StackEvidenceChecks` passed 9 tests.
  `python3 -B cybersprite/smoke.py` passed all 37. The documented
  `--stack-sample` pipeline exited 0 using the local Lean probe. Controls
  rejected stale bytes, overlaps, incomplete maps, bad guards, word units,
  invalid pointers, unmatched arrivals, missing costs and a peak below
  reservations. The same eight calls also drained queues peaking at 1 and 8.
- On the synthetic changing queue peaking at 4, fixed showed 768 bytes
  of depth and 3328 unchanged out of 4096 usable. Adaptive had the same
  fill depth and a 1024-byte pointer depth. Its extra 256 bytes left
  3072 usable by observation. A separate untouched buffer showed zero
  fill depth even with a pointer 2048 bytes below the top.
- The 16-byte guard raised the physical stack to 4112. Monitor off and
  on reserved 4144 and 4192 bytes including layout gaps, leaving 80 and
  32 of 4224. The on layout passed at 4192 and failed at 4191. Peak RAM
  stayed unknown. Monitoring added 32 observed stack bytes and eight
  instructions per path by construction. Off totals were 56 reference,
  48 fixed compact, 54 adaptive and 60 with veto. **Adaptive lost six
  instructions to fixed and veto lost twelve** in both modes.

These are arithmetic fixtures. The supplied runtime report at `f014821`
lists a 4096-byte stack within 11840 reserved console bytes. That build
is absent here. Its stack use remains unknown. No guest run, model trial,
worst-case bound, MCU fit, timing claim or full repository gate. The
external gate remains pending. Lean covers the restricted blocks only.

**Runtime handoff.** Supply linker intervals and matching snapshots for
the same offline COUNT_LT 7 ELF. Identify guard space within the physical
budget, sample minimum SP through dispatch and veto recovery, and replay
the same bursts with monitoring off and on. Include probe overhead in
cold-through-shutdown totals. Report per-run peak RAM separately. No new
transform requested.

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
