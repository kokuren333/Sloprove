# Audit RV64 threshold ELF bytes and RAM budgets across monitor loads

2026-12-15 · Reviewed the preliminary comparison, [research notes](../spec/RecompileResearch.md)
and [RV64 contract](../spec/RecompileRV64.md). Checked these primary sources
before implementing the [offline audit](rv64/README.md#audit-a-shared-count_lt-7-elf).

- [System V ELF gABI 4.2 §§7.1–7.4](https://gabi.xinuos.com/v42/elf/07-pheader.html)
  maps the first `p_filesz` bytes of PT_LOAD and zeroes the remaining
  `p_memsz` tail. PF_X is bit 0. Check file bounds, alignment congruence
  and executable coverage at the supplied PCs. Identity mapping and
  charging all gaps are explicit assumptions for one flat RAM region.
- [RISC-V psABI v1.0 §§8.1.1, 8.1.7](https://docs.riscv.org/reference/abi/v1.0/riscv-elf-object-files.html)
  assigns EM_RISCV 243 and permits halfword alignment under EF_RISCV_RVC.
  Require ELFCLASS64, little endian, zero flags and four-byte block alignment.
  Ignore PT_RISCV_ATTRIBUTES metadata. Headers alone cannot identify the
  intended comparison, so decode both blocks and match current Lean output.
- [Zephyr thread analyzer](https://docs.zephyrproject.org/latest/services/debugging/thread-analyzer.html)
  observes thread usage at runtime. Its QEMU x86 example shows 284 then
  376 bytes of 1024 for one thread and 504 of 512 for the analyzer.
  ELF gives static reservations only. Keep monitoring costs, stack usage
  and peak allocation separate. Reject using file length or machine RAM
  as a peak estimate. The x86 observations supply no RV64 bound.

## Checks and results

- `python3 -B cybersprite/smoke.py ThresholdChecks FootprintChecks` passed
  13 tests. `python3 -B cybersprite/smoke.py` passed all 28. The sample
  pipeline exited 0. The 132-byte ELF loaded 12 initialized bytes and
  20 zero-fill bytes, accepted at 32 and refused at 31. A split layout
  charged 20 gap bytes within 48 resident bytes. Controls rejected stale
  cutoffs, misalignment, short or non-executable ranges, overlaps, overflow,
  mismatched streams, double publication and undercounted recovery.
- Local Clang lacked an RV64 target. Linked Lean bytes in memory with
  LLD 23.1.1 using `-m elf64lriscv`, an RX load at 0x80000000 and a
  writable load with 64 bytes of 16-aligned BSS. Checked both with
  `llvm-readobj --program-headers`. A 32-byte property note following
  BSS made the entire writable load file-backed. Placing the note and
  data before BSS reduced ELF length from 5160 to 5096 and initialized
  bytes from 108 to 44. **Neither layout saved RAM.** Both charged
  112 bytes including a four-byte gap, failing at 80 and 111. The smoke
  test replays those program header sizes without a linker dependency.
- All eight synthetic runs committed three alerts over eight inputs.
  The 64-byte budget left 16 bytes off and 8 on after reservations.
  Off totals were 56 reference, 48 fixed compact, 54 adaptive and
  60 with veto. Monitoring added eight instructions per path by construction.
  Adaptive lost six to fixed. These are arithmetic controls only.
  Separately, published runtime evidence at `5900ae2` reports 59380
  adaptive versus 58314 fixed, a 1066-instruction loss. That revision
  is absent here and its measurements remain unreproduced.

No guest execution, measured peak RAM, MCU fit, speed claim, model run
or full verification gate. The gate runs externally. Lean covers the
restricted blocks. The ELF reader, observations and accounting are empirical.

**Runtime handoff** — supply a shared ELF and map addresses from the
same build. Replay one 256-sample batch per policy with monitoring off
and on, including a veto at x = 7. Record stack reservations, observed
high water, peak allocation and cold through shutdown instruction totals.
Keep writable zero-fill last and compare both file and resident sizes.
No new transform requested.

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
