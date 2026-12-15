# Check Lean RV64 threshold bytes and compare paired runtime traces

2026-12-15 · Reviewed the preliminary comparison and the local
[RV64 contract](../spec/RecompileRV64.md) before editing. Rechecked
these primary sources for the [offline comparator](rv64/README.md).

- [RISC-V Opcodes rv_i](https://raw.githubusercontent.com/riscv/riscv-opcodes/master/extensions/rv_i)
  gives ADDI and SLTI opcode 0x13 with funct3 0 and 2. SLT requires
  0x33, funct3 2 and funct7 0. Decode the little-endian fields and
  check every register. The table permits many operands outside this
  contract. [ISA 20260120 §§1.1.4.1–2](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
  defines the signed immediate and signed comparisons. Check negative
  inputs and both destination registers independently of Lean.
- [QEMU TCG plugins, Instructions](https://www.qemu.org/docs/master/devel/tcg-plugins.html)
  describes callbacks before execution and suggests observing the next
  instruction to confirm completion. Static decoding constrains what
  could run. A dispatch count still leaves completion and publication
  unknown. Require ordered fallthrough observations and a separate
  commit list. Reject result-only comparison because a vetoed attempt
  and its retry agree on a0 even when both publish.

## Decision and local results

Use the existing Mask compiler, VM encoding and lift, then RV64 emission
and recompilation with original fuel 2. Reserve three body instructions
before a trial so a late veto can retry the pair. The one-slot policy
clears on veto. These are offline trace conventions inspired by
[Hosted](../spec/RecompileHosted.md) and [Reuse](../spec/RecompileReuse.md).
Their Neural proofs do not cover these traces.

- `LEAN_PATH=.lake/build/lib/lean lean -DwarningAsError=true --run cybersprite/rv64/Threshold.lean`
  exited 0 with Lean 4.36.0. The emitted pair `930570003325b500` and
  single `13257500` used two and one instructions. At i32 extrema,
  −1, 6, 7 and 8 both matched VM results, with a1 respectively 7
  and 100. Live scratch retained the pair. A valid rewrite for cutoff 8
  returned 1 at x = 7 where the requested rewrite returned 0.
- `python3 -B cybersprite/smoke.py` exited 0 with 15 tests before
  and 21 after. All 96 individual bit flips failed decoding. Tests
  covered low fuel, retry reserve, malformed and unknown offers,
  stale source and reuse, wrong scratch, missing retry, duplicate
  publication and layout errors. A 512-call trace padded to 262144
  bytes passed. One extra call or byte failed.
- The [sample pipeline](rv64/README.md) exited 0. Eight paired calls,
  two hits and one injected veto yielded eight commits and 16 versus
  10 body instructions. Six additional overhead instructions break
  even. Synthetic counter tests at five, six and seven extra gave
  +1, 0 and −1 instructions saved. Keeping both blocks needs at least
  12 aligned bytes against 8 for a pair alone.

No guest boot, runtime instrumentation, actual peak RAM, full-path gain,
model run or full verification gate here. CLI, counter integrity and
rollback are outside the block proof. The full gate is external.

**Runtime lane recommendation** — emit the paired trace from cold,
network-free runs with actual post-block registers, one veto at x = 7,
publication provenance, linker offsets, RAM high-water mark and
independent instruction totals. Compare identical inputs with reuse
offered on consecutive calls. No new transform is required.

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
