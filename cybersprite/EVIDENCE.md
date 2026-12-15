# Check compact AxiomLang predicates against RV64 bytes and MCU budgets

2026-12-15 · Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md) and supplied lane evidence.
Independently checked both primary sources before editing.

- [CEL-Go codelab, compile lines 363–370](https://raw.githubusercontent.com/cel-expr/cel-go/master/codelab/solution/codelab.go)
  checks `env.Compile` errors and compares `ast.OutputType()` with a
  separately supplied type. Require Bool from `infer [.int]`. Both 7
  and 8 type-check, so compare the erased conditional to the fixed
  Mask before the unary VM encoder sees the submitted literal.
- [Wasmtime Module::deserialize, Unsafety](https://docs.wasmtime.dev/api/wasmtime/struct.Module.html#method.deserialize)
  lightly validates serialized modules and relies on the caller for
  unchanged serializer or precompiler output. A version match alone
  cannot establish that property. CEL checks source shape and type.
  Executable identity needs another check. Bind the source and local
  policy to both Lean blocks and recheck the full owned ELF, including
  padding, before simulated use. Neither source certifies RV64 behavior.

Compile the inferred expression itself. Reject model-supplied bytes
and sample-only agreement as admission criteria. Use the bounded
[local fixture](rv64/README.md#replay-one-compact-predicate) until an
exact sibling byte string is available. The supplied product and AI
harness reports describe related checks. Interoperability is open.

## Offline results

```sh
printf '%s' 'v1 i32->bool x<7' | python3 -B cybersprite/rv64/predicate.py
python3 -B cybersprite/smoke.py PredicateChecks
python3 -B cybersprite/smoke.py
```

The sample exited 0. All six focused and all 67 lane tests passed.
The 16-byte input has a 26-byte cap, three Raw nodes and depth two.
Lean 4.36.0 checked six VM instructions in 39 bits at three slots and
fuel six under a 30 second process timeout. The independent decoder
matched `930570003325b500` and `13257500` with source fuel two.
Both registers agreed with their respective expectations on signed
i32 extrema, −1, 6, 7 and 8. The pair left a1 at 7 and the single at 100.

Wrong intent including the minimum i32 literal, out-of-range data,
stale format or policy, malformed input, changed blocks, padding or
copied data, live scratch, low fuel and insufficient retry reserve
were refused. Two repeats of the maximum gave two decision hits.
A flipped final private bit was discarded. One pair retry restored
zero and retained the pair selection. The stream published three once.
A second mismatch stopped before publication.

The synthetic 320-byte ELF reserves 144 bytes of flash. Stack, state
and initialized data reserve 304 SRAM bytes. Adding the 32-byte monitor
exceeded the 320-byte SRAM budget by 16 and blocked replay for that load.
Observed peak and proved RAM bound remain unknown.

| Monitor off | Block instructions | Assigned total | Extra over fixed |
| --- | ---: | ---: | ---: |
| Reference pair | 16 | 68 | 8 |
| Fixed single | 8 | 60 | 0 |
| Trial | 9 | 66 | 6 |
| Veto | 11 | 72 | 12 |

Static compact won. The MCU fixture assigns 12 startup, eight dispatch
and 32 other instructions to each run. Trial adds three checking and
two reuse. Veto adds four recovery plus the two retry instructions.
No host overhead is priced. No model or token comparison, QEMU boot,
measured total, physical fit, speed or OS security result. Lean covers
restricted block semantics. Parsing, intent binding, replay, recovery
and memory admission are executable checks. No new theorem or change
to proof coverage. Full verification and commits remain external.

**Handoff.** Product should supply the exact versioned predicate bytes,
including the terminator rule and one wrong-cutoff fixture. Runtime
can then compare the same eight inputs, a1 values and last-call veto
against both fixed and staged runs with linked flash and SRAM maps,
peak evidence and whole-run counters. No new transform required.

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
