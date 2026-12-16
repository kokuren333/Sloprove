# Prove Wasm fib2 predicate loads through branch selection

2026-12-16 · Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
published handoffs and supervisor pilot notes. Independently checked
these two primary sources before editing.

- [WebAssembly Core 3.0, local.get, 2026-12-11](https://webassembly.github.io/spec/core/exec/instructions.html#exec-local-get)
  takes the value at the indexed local in the current state and pushes
  it. Validation ensures that the entry exists. Start with an initialized
  i32 local zero, model the load and preserve the locals separately from
  the operand stack. The rule alone cannot establish the function type.
- [WABT binary reader, main, lines 868–873 and 914–919](https://raw.githubusercontent.com/WebAssembly/wabt/main/src/binary-reader.cc)
  uses `ReadIndex` before `OnLocalGetExpr` and `ReadS32Leb128` before
  `OnI32ConstExpr`. These decode distinct immediates without proving
  their effect. Require complete instruction tokens `20 00` and `41 02`
  at the decoded loop header. Reject searching for the byte sequence
  inside opaque data or immediates.

[WasmCheck.lean](WasmCheck.lean) now proves the predicate **from the
operand loads to block entry**. `fib_decode` shows that successful decoding
of a body payload starting with the [recorded prefix](coverage.json)
consumes the local declaration group and five chunks, for any suffix.
`fib_header_sound` is part of `accept_sound` for every folded body with
that instruction prefix. The proof evaluates both expanded predicates
on the same initialized i32 locals and any incoming i32 stack. They
select the first arm exactly when unsigned local zero is at least two,
preserving all locals and the stack below the condition.

The loop marker locates the site. The theorem begins just inside it.
Local types and initialization, decoding according to all of Core,
arm execution, recursion, back edges and full module behavior remain
outside the proof. The conditional result adds no admission rule for
other valid predicates. A changed operand in the candidate still fails
exact reconstruction. The executable checker and limits are unchanged.

**Checks on 2026-12-16.** Lean 4.36.0 passed
`lean -DwarningAsError=true self-improvement/WasmCheck.lean`. Kernel
examples decoded a complete synthetic body and checked both expansions
on 0, 1, 2 and 0xffffffff with a second local and a retained stack value.
The restricted evaluator declined a missing local, index one and
constant three. Axiom inspection of `fib_decode`, `fib_header_sound`
and `accept_sound` found only propext, Quot.sound and Classical.choice
in aggregate.

Both [CLI previews](#run-and-contract) and
`python3 -B self-improvement/wasm_checks.py` passed. Both real body
prefixes matched the expected decoded tokens. Two well-typed candidate
mutations changed the local index or the constant after proposal checks.
Lean refused each twice with identical unchanged fallback. An input
without the referenced local failed Node validation twice. The optional
fixture checks ran twice, reproducing 122 checkpoints, 5360 ordered
calls, 72 changed ticks, the dirty-memory mismatch and 63 fib checks.
Only the seven hash-pinned inputs ran. No generated Wasm was executed.

**No additional size gain.** On fib2-Oz the fold still saved one byte
(164 → 163), matching the SHA-256 of Binaryen 119 on the same input.
All four [Binaryen comparisons](#reproduction-and-checks) reproduced.
Watris at 2708 bytes under fresh zero still lost by nine to 2699.
The independent fold on the original lost by four (2984 versus 2980).

| Input and pass | Lean process ms, runs 1 and 2 | Rest including Node ms |
|---|---:|---:|
| Watris zero | 3350.2, 3219.9 | 129.9, 129.5 |
| Watris fold | 3433.1, 3478.8 | 137.0, 136.4 |
| Pilot fold | 3379.2, 3397.8 | 136.2, 136.5 |
| fib2-Oz fold | 3327.8, 3285.2 | 129.4, 129.2 |

[Timing samples](coverage.json) use `perf_counter_ns` in
[wasm_checks.py](wasm_checks.py). The Lean process includes startup,
elaboration, proofs and pair evaluation. Both fib2-Oz samples exceeded
the previous 2447.8 and 2870.6 ms. The rest includes both Node
validations. Two samples cannot isolate proof cost or predict game speed.

**Research handoff.** Following the published Watris vector decoding
work at `ab6bb3bb`, please prove that the type and function sections,
import count and body framing bind fib2 body zero to an i32 parameter
at index zero. The extra declared i32 local alone cannot establish that
binding. Then connect `br 1` to loop re-entry. No sibling revision is
assumed in this checkout.

## Prior dispatch proof

2026-12-16 · [Core if execution](https://webassembly.github.io/spec/core/exec/instructions.html#exec-if)
requires popping the condition. [Binaryen visitIf](https://raw.githubusercontent.com/WebAssembly/binaryen/main/src/passes/OptimizeInstructions.cpp)
can exchange arms and flip hints. The fib2 site lacks an explicit else.
Kept both arms in place and folded the predicate. At decoded instruction
3 in body 0, `49 45 04 40` became `4f 04 40`, reducing the body payload
42 → 41 and the code payload 44 → 43. All three Watris sites also
feed empty-result if instructions.

`dispatch_sound` covers arbitrary common branch observers. `fib_dispatch`
starts with stack `2 :: x :: rest`. Balanced bodies and equal decoded
arms are required, distinguishing absent and empty else. Prior checks
accepted a nested if, refused changed arms, signed ge and a changed
recursive argument, and rejected malformed control delimiters.

## Prior byte pair witnesses

2026-12-16 · The preceding increment required Lean acceptance for both
passes. Its primary comparisons follow.

- [WebAssembly Core 3.0 numerics, 2026-12-11](https://webassembly.github.io/spec/core/exec/numerics.html#op-ieqz)
  specifies 0 or 1 for integer tests. Signed order uses signed
  interpretation. The [binary table](https://webassembly.github.io/spec/core/binary/instructions.html#binary-instr)
  assigns 49 and 4f hex to unsigned lt and ge, 48 and 4e to signed.
  Model 32-bit operands with BitVec, use toNat and toInt separately,
  and prove the effect of each following eqz on the stack.
- [LLVM Instructions.cpp, CmpInst::getInversePredicate](https://www.llvm.org/docs/doxygen/Instructions_8cpp_source.html#l03807)
  maps ULT to UGE and SLT to SGE in the ten integer cases at lines
  3810–3819. LLVM operates on typed IR. It supplies no Wasm instruction
  boundaries or enclosing sizes. Require an independent bounded decoder,
  exact reconstruction of both byte strings and a fresh candidate decode.
  Reject raw substitution even if both modules validate.

[WasmCheck.lean](WasmCheck.lean) separates the model, implementation and
proofs. `accept_sound` gives a decoded witness, exact source and smaller
candidate, and matching decoded target payload with identical surrounding
bytes. Both body and section lengths are rebuilt. The proof covers two
restricted models.

- `chunks_sound` handles all ten i32 predicates, repeated eqz, arbitrary
  stacks including underflow and arbitrary common straight-line effects
  for unchanged instructions. Branches, calls and loops have no Wasm
  control semantics in this model.
- `zero_sound` proves successful initialization and equal byte values
  at every address for any capacity of at least one page, on initially
  zero memory. Every write fits the first page. No earlier write touches
  the final nonempty all-zero range. Host freshness remains an assertion.

The fixed Lean source is checked on each adoption. Original and candidate
travel only as binary stdin. No proof cache or generated source. Missing
Lean, timeout, nonzero exit, unexpected response or refusal preserves the
input. The theorem concerns the Lean function. Its correspondence to Core,
process I/O, Node, Python preconditions, metadata policy and full module
behavior remain outside the proof. No VM, kernel or upstream gate changes.

Self-contained controls also rejected a changed metadata
byte, immediate `41 49 45`, padded code length, overlap, nonzero final data,
out-of-bounds writes and absent freshness. Checker error, timeout, missing
executable, ambiguous stdout and size limit all kept the original. Tests
retain idempotence, 128-byte length transitions and exclusive output.

## Watris baseline and retained contract

- [WebAssembly Core, 9 October 2026, binary modules](https://www.w3.org/TR/2026/CRD-wasm-core-2-20261009/#binary-module)
  requires a matching data count when code contains a data index. Require
  valid input and decline section 12 altogether. This excludes indexed
  code without guessing where an instruction starts in arbitrary bytes.
- [Binaryen MemoryPacking, main, lines 180–277](https://raw.githubusercontent.com/WebAssembly/binaryen/main/src/passes/MemoryPacking.cpp)
  checks imported memory via `zeroFilledMemory`. Its overlap analysis
  considers writes observable after a later trap, using declared minimum
  pages to establish bounds. Adopt that bound for every segment and
  reject every earlier intersection with the removed range. Do not infer
  fresh memory from successful validation. This source describes main.
  The byte comparison below uses local Binaryen 119.

**Watris lost by nine bytes to assumption-matched Binaryen.** The
[optimizer](wasm_opt.py) removed the final segment, index 2 of 3, at
offset 6800. Its 272 zeros and seven header bytes cost 279 bytes, 9.34%
of the original. The 75-byte trailing target_features section survived.
The result matched the pinned pilot byte for byte, SHA-256
`b04b9be52dbda4c9902390048450db0cbb6c22d25d7a4e6a7d6751ea44f29f74`.

| Watris input or transform | Bytes | Gain over original | Fresh zero required |
|---|---:|---:|---|
| Original or default fallback | 2987 | 0 | No |
| Compare fold only | 2984 | 3 | No |
| Binaryen -Oz --strip-producers | 2980 | 7 | No |
| Elide zero active | 2708 | 279 | Yes |
| Compare fold on pilot | 2705 | 282 | Yes, inherited |
| Binaryen with --zero-filled-memory | 2699 | 288 | Yes |

## Run and contract

From the repository root with the fixture environment variable set,
Python 3.14.4, Node 26.13.1 and Lean 4.36.0 on PATH, these previews and checks passed.

```sh
python3 -B self-improvement/wasm_opt.py "$SLOPROVE_WASM_FIXTURES/original.wasm" --fresh-zero
python3 -B self-improvement/wasm_opt.py "$SLOPROVE_WASM_FIXTURES/fib2-Oz.wasm" --fold-comparisons
python3 -B self-improvement/wasm_checks.py
```

Add `-o result.wasm` to create a new file, including an unchanged copy on
fallback. Inspect `changed` and `checks` in the single `sloprove-wasm-v1`
JSON report. With neither switch the default pass returns the original.
Oversized files and file errors exit 2. Unsupported or invalid bytes can
pass through unchanged. Only changed outputs have two successful Node
`WebAssembly.validate` checks, one per module, five seconds each.

`elide-zero-active-v1` requires the caller to assert exclusive, zeroed
memory immediately before segment writes. The tool cannot inspect the
future host. Require one unshared memory32 with 1–16 minimum pages,
only function or memory imports and constant i32 offsets into memory 0.
Only the nonempty final active segment can go. Keep earlier segments
verbatim and in order. Recompute the SHA-bound plan before application,
reparse the edit and compare every byte of both minimum memory images.
All writes fit there, so additional host pages remain untouched. The
remaining initialization and start code stay intact. Reject a stale plan.

Both passes take Wasm v1 up to 1 MiB and 256 sections. Preserve producers
and target_features byte for byte and decline other custom sections,
including names and relocations. Limits on decoded vectors are 256
imports, segments, function bodies or local groups per body as applicable.
Edits require an input at most 8192 bytes, a ten-second Lean process
limit, minimal size fields of at most two bytes in scanned frames and
at most 1024 chunks per decoded body. One comparison and its consecutive
eqz instructions count as one chunk. Data mode 0 or 2 with memory 0
uses canonical nonnegative i32 offsets of at most three bytes. No size
gain, unsupported syntax or a failed check keeps the input.

## Independent comparison fold

- [Core integer semantics](https://webassembly.github.io/spec/core/exec/numerics.html#op-ieqz)
  give comparison results 0 or 1. Testing that result for zero complements
  the relation. Check truth values on less, equal and greater separately
  for signed and unsigned order. Floating-point ordering would need NaNs.
- [Binaryen OptimizeInstructions, main, lines 1121–1124 and 5665–5686](https://raw.githubusercontent.com/WebAssembly/binaryen/main/src/passes/OptimizeInstructions.cpp)
  inverts a relational child of EqZInt32 in its expression tree.
  [LLVM instruction definitions, lines 69–79](https://raw.githubusercontent.com/llvm/llvm-project/main/llvm/lib/Target/WebAssembly/WebAssemblyInstrInteger.td)
  assign 0x48/0x4e to signed lt/ge and 0x49/0x4f to unsigned.
  Use a closed decoder and adjacent instructions. Raw byte matching
  would corrupt the immediate in `41 48 45`.

`fold-i32-compare-eqz-v1` needs no memory assumption. It checks decoded
comparison truth tables and exact surrounding tokens after rewriting.
The Python scan allows up to 65,536 instructions per body, integer locals, simple
block types, direct calls and a subset of control, variable, memory and
numeric operations. Unsupported opcodes anywhere decline the whole pass.
The three Watris folds leave a four-byte loss to ordinary Binaryen.
Neither Binaryen Watris artifact had another eligible pair.

On [LLVM Shootout fib2](https://github.com/llvm/llvm-test-suite/blob/991f4160d4d6019d00064127d0a50ef905cc057e/SingleSource/Benchmarks/Shootout/fib2.c)
the O2 input and its Binaryen result stayed at 184 and 176 bytes.
Clang Oz shrank from 164 to **163** by replacing unsigned lt then eqz
with unsigned ge. Running Binaryen on the same Oz input produced exactly
the same SHA-256. No toolchain win. Only the exported fib kernel was used.

## Reproduction and checks

[Coverage](coverage.json) records fixture and folded module sizes and
SHA-256 values, limits and replay totals. All 13 entries passed
`sha256sum -c SHA256SUMS` in the supplied directory. Source build
provenance from the fixture notes follows. No upstream rebuild here.
The notes specify Clang 20 for Watris. Local default Clang reports 23.1.1
and wasm-ld reports 20.0.0. Use the pinned digests to identify inputs.

- [Watris sources](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris)
  with their headers use `clang --target=wasm32 -ffreestanding -nostdlib -DNDEBUG -Oz -flto main.c utils.c -Wl,-zstack-size=1024,--no-entry,--import-memory,--initial-memory=65536,--max-memory=65536,--global-base=6560,--strip-all,--gc-sections,--lto-O3 -o original.wasm`.
- LLVM fixture recipe uses `clang --target=wasm32 -ffreestanding -nostdlib --sysroot="$WASM_SYSROOT" -Oz fib2.c -Wl,--no-entry,--export=fib,--strip-all -o fib2-Oz.wasm`
  with an Emscripten sysroot. Substitute O2 in both places for O2.
- Reran `wasm-opt -Oz --strip-producers - -o -` on original bytes, then
  added `--zero-filled-memory`. Ran `wasm-opt -Oz - -o -` on both LLVM
  inputs. Binaryen 119 (version_119-69-g34906bfbc) reproduced all three
  supplied comparator hashes. The fourth matched the folded Oz hash.

[Smoke checks](wasm_checks.py) passed directly and through the Wasm
hook in [smoke.py](smoke.py). With the fixture variable unset only the
optional pinned checks skipped. Synthetic controls cover signed and
overflowing LEBs, size boundary crossings, overlap, out-of-bounds writes,
dynamic offsets, passive data, valid data.drop and missing data count,
unsupported memory types, stale plans, invalid modules, metadata,
unavailable validation and deterministic fallback. The mocked exclusive
writer returned the preview bytes. All ten i32 relations passed and an
injected signedness error failed the equivalence check.

Only seven supplied, hash-checked modules ran, with a ten-second Node
limit. The original, pilot and both Watris comparators matched all 65,536
bytes after instantiation, start and every update, plus all 5,360 ordered
import names and arguments per run. Of 120 ticks, 72 changed bytes in
[6800, 7054), excluding the gamepad and its last-state byte. With byte
6800 preset to 165 the original cleared it and the pilot retained 165.
The three pinned fib modules matched the recurrence starting at 1,1 for
inputs 0 through 20, 63 checks. Newly folded modules received validation,
structural and Lean checks. No execution of generated Wasm.

The headless shim returns zero for disk calls and records drawing and
sound calls. Rendering, audio, deployment and general equivalence remain
untested. Only the Wasm hook ran from the broader smoke suite. Full
verification stays with the supervisor.

## Earlier Max8 selector costs and maximum expiration

2026-12-16. **Retain fixed scan.** The prior 17,202-event loss breaks
down into 14,645 modeled events over scan with increasing values, 4,064
extra for 254 expirations and 1,507 saved writes. On the new 24-cell
diagnostic the frozen cache rule lost 90,705 to scan and saved 3,548
over the prior deque rule. All 13 policies returned `[8,8,5,9,8]` on
public max8-v1. The published Runtime replay also favored recomputation
on its own inputs. Its guest instructions are separate from these counts.

Reviewed the preliminary comparison and published handoffs. Independently
checked both primary sources before editing.

- [NIST/SEMATECH §5.3.3.2](https://www.itl.nist.gov/div898/handbook/pri/section3/pri332.htm)
  places each of four dosages once in each of three furnace runs.
  Likewise, hold starts fixed and replay each pattern once per schedule.
  The design controls comparisons within a block. Our deterministic
  replay has no randomized replicates or statistical inference.
- [Bottleneck 1.3.7.post0.dev7 move_argmax](https://bottleneck.readthedocs.io/en/latest/bottleneck.move.html#bottleneck.move.move_argmax)
  counts from the right and picks the rightmost tie. Width eight gives
  offset zero on increasing values and seven on decreasing values.
  This predicts which outgoing winners expire and motivates a tied
  control. Its float64 offsets cannot validate signed i32 outputs.
  We check every ordered maximum with the existing slice oracle.

## Replay the paired diagnostic

```sh
python3 -B self-improvement/max8_bench.py --paired
```

Standard Python 3.10+, built-in inputs only. The [launcher](max8_bench.py)
emits one `sloprove-bench-v1` JSON object, variant `causal-cache-paired-v1`,
status `fixture`. The [contract](max8_spec.py) allows 8–8,200 signed i32
samples and 1–1,025 valid zero-based starts per row. Each cell starts
cold with 1,025 windows. The five training rows and ten-rule search
stay unchanged. Require deque k=2 before and cache k=2 after, frozen
before generating the diagnostic. Reject retuning on the reused schedules.
Only observed strides drive decisions. The public fixture remains separate.

For each of the six schedules below, start at zero and repeat its runs
for 1,024 transitions. Reset the LCG to 51, advance with
`(1664525 * state + 1013904223) mod 2^32` and subtract 2^31 for each
sample through the final window. Use that prefix in original, ascending
and descending order. The separate duplicate control alternates i32
minimum and maximum, starting with minimum. Equal spans share inputs.
These are paired diagnostics on previously seen schedules.

| Pattern | Scan | Deque | Cache | Before | After | After expirations | After switches |
|---|---:|---:|---:|---:|---:|---:|---:|
| Increasing | 270684 | 313812 | 267648 | 292977 | 285329 | 0 | 813 |
| Decreasing | 270684 | 313812 | 316800 | 292977 | 316305 | 1936 | 813 |
| Duplicates | 270684 | 324582 | 266112 | 295169 | 284361 | 0 | 813 |
| LCG order | 270684 | 326937 | 271255 | 295866 | 287446 | 227 | 813 |
| Whole panel | 1082736 | 1279143 | 1121815 | 1176989 | 1173441 | 2163 | 3252 |

**Schedule effect.** With identical increasing inputs and 512 steps of
each stride, bursts lost 2,117 to scan with 128 switches. gapFirst96And32
lost 226 with 15 switches. The difference includes cold entries and lost
reuse. On gapHeavy the selector never switched and still paid 5,125 for
five control events per window.

**Order effect.** Reversing increasing inputs added 30,976 across six
rows with identical decisions. Each expired winner costs 21 events
including eventual discard versus five for an increasing hit. Keeping a
surviving winner without rewriting saves one. Thus the whole panel lost
`4 × 14645 + 16 × 2163 − 2483 = 90705` to scan. The JSON gives per-cell
counts and regret against the cheapest fixed policy at each scope.
On gapFirst96And32 with duplicates the selector beat scan by 22 yet
lost 740 to fixed cache.

**Why the prior loss grew.** Replaying both historical schedule sets
with prefixes of the same increasing stream raised the loss from 7,219
to 14,645. On their original inputs the net expiration and write cost
fell from 3,038 to 2,557. Together these explain the increase from
10,257 to 17,202. The 481-event offset depends on both values and the
windows visited, so it cannot be attributed to the seed alone.

Training cost 397,712 including 20 generation and ranking events.
The four comparators cost 4,660,683. Adding the proposal gives 6,231,836
including 2,825,980 for checking. Paying setup once requires 1,426
identical panels for strict gain over the prior rule. The proposal never
breaks even against scan. Data preparation, diagnostic analysis, tests and
formatting are outside the model.

On Python 3.14.4 the [smoke hook](max8_checks.py) passed with
`python3 -B -c 'import max8_checks; max8_checks.smoke()'` from
`self-improvement/`. All five policies matched 24,600 ordered outputs
each. Tests checked departures directly against the seven survivors,
refused seven invalid or reused seeds and reproduced the prior loss.
A bad final maximum on bursts/duplicates forced one scan retry, added
17,431 and published 24,600 checked values. The proposal was rejected.
Two paired launches matched byte for byte and all three earlier reports
kept their original hashes.

Host simulation only. No native program, game, target transfer, L3 input,
timing or Lean certification of this selector. Supervisor verification
remains external. **Runtime handoff.** Replay bursts and gapFirst96And32
on RV64 with the same ascending and reversed seed-51 prefix, no writes.
Check ordered maxima and count guest instructions, expirations and
switches separately. No sibling code imported.

## Earlier frozen Max8 selector on disjoint stride schedules

2026-12-16. **Retain fixed scan.** On six new schedules the frozen cache
rule saved 7,993 modeled events over the prior deque rule and lost 17,202
to scan. The experiment cost 1,850,797 against 270,684 for one checked
scan panel. All 13 policies returned `[8,8,5,9,8]` on public max8-v1.
That fixture stays outside training and evaluation.

Reviewed the supplied preliminary comparison and published lane reports.
Reproduced the old training overlap on stride 1, stride 8 and alternating.
Independently checked both primary sources before editing.

- [scikit-learn 1.10.0 GroupKFold.split](https://scikit-learn.org/stable/modules/generated/sklearn.model_selection.GroupKFold.html)
  tests each group once across folds. Both rows of group 2 stay together
  in its two-fold example. Group by the repeated stride sequence across
  seeds. A seed-only split would admit all three overlaps again.
- [rsample 1.3.2 group_initial_split](https://rsample.tidymodels.org/reference/initial_split.html)
  keeps a group on one side of a single partition. Its separate
  `initial_time_split` takes a training prefix, which could split a
  recurring schedule. Use one predetermined partition with no fold
  averaging or per-trace tuning. Neither API checks causality or costs.

## Replay the schedule holdout

```sh
python3 -B self-improvement/max8_bench.py --holdout
```

The [launcher](max8_bench.py) needs standard Python 3.10+ and prints one
`sloprove-bench-v1` JSON object, variant `causal-cache-holdout-v1`, status
`fixture`. Built-in rows only, 8–8,200 signed i32 samples and 1–1,025
valid zero-based starts per row. Each cycle divides 1,024 transitions.
Compare expanded cycles at that horizon, including all rotations, against
training, both previous panels and earlier rows in this panel. The six
new schedules have zero overlap. The JSON records all run lengths and seeds.

Keep the cache pilot's five training traces, ten rules in the same order,
unit event weights and switching charges. Freeze cache k=2 before generating
samples from seeds 41–46. Each row starts cold. Only the observed stride
history drives the selector. Both evaluation panels have 3,072 steps of
each stride. Switches rose from 147 to 813, including 405 returns to scan
in the new panel. Sample values also changed, so this comparison cannot
isolate the effect of schedule alone.

| Trace | Scan | Deque | Cache | Before | After | After regret | Switches after |
|---|---:|---:|---:|---:|---:|---:|---:|
| adjacentHeavy | 41530 | 43009 | 38314 | 51078 | 46634 | 8320 | 512 |
| gapHeavy | 48698 | 66009 | 52309 | 53823 | 53823 | 5125 | 0 |
| bursts | 45114 | 54479 | 45192 | 48973 | 47669 | 2555 | 128 |
| gapBursts | 45114 | 54493 | 45238 | 48963 | 47577 | 2463 | 127 |
| gapFirst32 | 45114 | 54513 | 45220 | 46689 | 46137 | 1023 | 31 |
| gapFirst96And32 | 45114 | 54527 | 45333 | 46353 | 46046 | 932 | 15 |
| Whole panel | 270684 | 327030 | 271606 | 295879 | 287886 | 17202 | 813 |

Regret uses the best fixed policy at each stated scope. Cache won only
on adjacentHeavy. Training cost 397,712 including 20 generation and
ranking events. The four controls added 1,165,199 and the proposal
287,886. Checking accounted for 842,020 across all phases. With setup
paid once, strict gain over the prior selector needs 196 identical
panels. There is no break-even against scan. Input generation, partition
checks, report formatting and diagnostic tests are outside the model.

On Python 3.14.4 both earlier launcher reports stayed byte-identical.
The [smoke hook](max8_checks.py) passed with
`python3 -B -c 'import max8_checks; max8_checks.smoke()'` from
`self-improvement/`. Ten malformed partitions were refused before search,
including renamed, reseeded and rotated duplicates. All five evaluated
policies matched every ordered maximum. A separate bad final value on
bursts forced one checked scan retry, added 17,431 events and published
6,150 checked values overall. The proposal was rejected.

Synthetic host replay only. No program, game, target transfer, timing,
L3 input or Lean certification of this selector. Supervisor verification
remains external. **Runtime handoff.** Replay adjacentHeavy and gapHeavy
from the JSON descriptors against fixed scan on RV64. Check ordered
maxima independently and report guest switch and invalidation costs
separately from these modeled events. No sibling implementation imported.

## Earlier cached max8 reuse and selector break even against fixed scan

2026-12-16. **Retain fixed scan.** All 13 policies returned `[8,8,5,9,8]`
on public max8-v1. On 6,150 fresh synthetic windows, fixed cache lost by
694 modeled events to scan. The frozen cache rule saved 2,476 over the
prior deque rule but lost 10,257 to scan. End to end the experiment cost
1,831,154 against 270,684 for one checked scan panel.

Reviewed the supplied preliminary comparison, local recompilation notes
and published lane reports. Independently checked these primary sources
before editing.

- [Bottleneck 1.3.7 move_argmax](https://bottleneck.readthedocs.io/en/stable/bottleneck.move.html#bottleneck.move.move_argmax)
  returns the rightmost tie as a float64 position counted from the right.
  Increasing windows give zero and decreasing windows give width minus
  one. Use the newest equal winner and test both extremes. Store an
  absolute integer index to compare directly with the next start.
- [Rust Iterator::max_by_key](https://doc.rust-lang.org/core/iter/trait.Iterator.html#method.max_by_key)
  keeps the last item at the greatest key and returns `None` on empty
  input. Apply the same tie rule when reseeding left to right. This
  reduction specifies one result. Bottleneck specifies a moving series.
  Neither measures the work saved by retaining a single winner.
- [PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
  requires exact inverse state and recomputes the frame if `minvfunc`
  returns null. When the winner expires the pair cannot identify the
  runner-up. Charge a complete rescan even if the incoming value ties.

## Replay the cache experiment

```sh
python3 -B self-improvement/max8_bench.py --cache
```

The [launcher](max8_bench.py) runs offline with standard Python 3.10+
and prints one `sloprove-bench-v1` JSON object, variant `causal-cache-v2`,
status `fixture`. Built-in rows only. The [unchanged contract](max8_spec.py)
requires immutable tuples of 8–8,200 signed i32 samples and 1–1,025
valid zero-based starts. Validate the whole row before dispatch and check
every ordered output against the slice oracle before publication.

The [cache](max8.py) holds one index and value per row. With stride one,
a surviving winner dominates the seven retained samples. Compare only
the incoming sample and replace on equality. A missing or expired winner
requires eight reads and seven comparisons. Clear on every nonunit step,
including repeats and reversals. Rejected storing just the value because
an outgoing equal value alone cannot distinguish the last copy. The
published runtime evidence also considers edits between requests. Here
the immutable row rules those out. No sibling code or L3 input was used.

Reuse the five training rows below. Compare scan, deque, cache and the
prior frozen deque k=2 first. These cost 28,450, 34,403, 28,522 and
30,437 events. Rank deque thresholds 2, 1, 4, 8, 16 then cache thresholds
1, 2, 4, 8, 16 with the prior score counted once and earlier ties kept.
Freeze **cache k=2** at 29,988 before generating seeds 31–36. Integers
in the report denote deque thresholds. Both rules enter reuse on the
second consecutive observed unit stride and return to scan on a gap.
Only sample streams are fresh. Stride patterns repeat by design.

| Trace | Scan | Deque | Cache | Before | After | After regret | Switches after |
|---|---:|---:|---:|---:|---:|---:|---:|
| Stride 1 | 37946 | 31571 | 31006 | 34663 | 34104 | 3098 | 1 |
| Stride 8 | 52282 | 77456 | 59456 | 57407 | 57407 | 5125 | 0 |
| Alternating | 45114 | 54481 | 45115 | 50239 | 50239 | 5125 | 0 |
| Blocks of 8 | 45114 | 54497 | 45333 | 48708 | 47465 | 2351 | 128 |
| Blocks of 64 | 45114 | 54501 | 45233 | 46343 | 45950 | 836 | 16 |
| Blocks of 512 | 45114 | 54516 | 45235 | 46057 | 45776 | 662 | 2 |
| Whole panel | 270684 | 327022 | 271378 | 283417 | 280941 | 10257 | 147 |

### Two break even calculations

Keep the earlier event weights and switch charges below. For **fixed
cache minus scan**, each cold seed costs six extra events for detection,
remembering, lookup, seed, pair write and eventual discard. A gap adds
invalidation to those six. Expiry adds an index test and expiry event
to the six. Reuse saves 13 reads and comparisons less four control
events and one extra write if the winner changes. The observed difference
is `6×6 + 7×3072 + 8×383 + 291 − 9×2689 = 694`. At those same miss and
update counts, strict gain needs 2,767 reuses. This is a conditional
threshold for additional unchanged hits. Changing the input mix can
also change expiry and write counts.

For **selector search**, training cost 397,712 including 20 generation
and ranking events. The four held-out controls added 1,152,501 and the
proposal 280,941. Oracle validation, scans and output checks accounted
for 842,020 across all phases. Strict gain against the prior rule takes
627 identical panels with setup paid once. There is no break-even
against scan. Reject on cost. The diagnostic fixture and tests are
outside these totals.

### Checks and handoff

Both launcher modes and the [max8 smoke hook](max8_checks.py) passed
on Python 3.14.4. The default JSON stayed byte-identical and the expanded
report matched [coverage](coverage.json). Run the hook alone with
`python3 -B -c 'import sys; sys.path.insert(0,"self-improvement"); import max8_checks; max8_checks.smoke()'`.
All 1,024 binary streams of length ten at starts 0, 1, 2 matched ordered
maxima and expected expirations. Ten decreasing windows forced ten seeds
and cost 469 against scan's 391. Ten equal windows used one seed and
cost 325. After three gaps, two, three and four unchanged hits gave
deltas +9, 0 and −9. The cost identity matched all eleven panel rows.
Signed extremes, divergent suffixes and invalid ranges passed. Injected
training corruption excluded cache k=2 and increased cost. A separate
held-out fault charged six scan retries, published only the 6,150 checked
values and rejected the rule.

Host simulation only. No native program or game, target or program holdout,
timing, guest measurement or Lean proof of max8. The supervisor gate remains
external. **Research handoff.** Please prove that an absolute rightmost
argmax in a signed eight-element window remains exact after one forward
step and comparison with the incoming sample when the index survives.
Include equality, expiry and cold reseeding after gaps. Keep this
transform outside verified selection pending independent checks.

## Earlier bounded max8 selector search with checked fixed policies

2026-12-16. **Retain fixed scan.** On 6,150 held-out synthetic windows
the frozen rule saved 12,477 modeled events over the original rule but
lost 12,741 to scan. The full experiment cost 1,394,542 against 270,684
for one checked scan panel. All seven policies returned `[8,8,5,9,8]`
on public max8-v1. The fixture is outside both panels.

Reviewed the preliminary comparison, local recompilation notes and
supplied lane evidence. Independently checked these primary sources.

- [SciPy 1.18.0 maximum_filter1d](https://docs.scipy.org/doc/scipy/reference/generated/scipy.ndimage.maximum_filter1d.html)
  documents linear MAXLIST work independent of width and default
  reflection at the edges. Use a decreasing deque with indexed expiry.
  Reject padding and partial windows. Linear work over a dense stream
  gives no cost advantage by itself for sparse eight-item requests.
- [SQLite window functions §5](https://www.sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
  calls `xInverse(4)` then `xStep(8)` and reads 16 via `xValue` before
  eventual cleanup with `xFinal`. This separates state changes from
  reporting. Unlike that sum, a departing maximum cannot be subtracted
  to recover the next maximum. Keep smaller candidates and charge for
  removal, lookup and final disposal.
- [Tsallis-Switch, ICML 2021, §§1–2](https://proceedings.mlr.press/v139/rouyer21a/rouyer21a.pdf)
  charges a penalty when successive arms differ. Count each change
  here and also charge the actual state work in the model. These
  deterministic replays observe all policies offline. The paper's
  bandit pseudo-regret bounds do not carry over.

## Reproduce the max8 pilot

Run from the repository root with standard Python 3.10+.

```sh
python3 -B self-improvement/max8_bench.py
```

The [launcher](max8_bench.py) uses built-in data only and prints one
`sloprove-bench-v1` JSON object with status `fixture`. [Input checks](max8_spec.py)
require immutable tuples of 8–8,200 signed i32 samples and 1–1,025
zero-based integer starts in range. Check the entire row before any
dispatch. Every result must equal the independent slice maximum at
the same position. No caller data, executable proposals or L3 input.

[Strategies](max8.py) start cold per row. Fixed scan reads eight and
compares seven. Fixed deque expires the old index on stride one, keeps
the later equal maximum and rebuilds on every other stride. At most
eight entries survive. The causal rule switches from scan to a fresh
deque on the kth consecutive observed unit stride. A gap clears state
and falls back to scan. The decision uses only previous and current
starts. Reject choosing the cheapest policy per trace after seeing it.
Signed regret subtracts the cheapest complete fixed run at the stated
scope. The panel comparator uses one policy across all six traces.

The JSON gives each row's seed and repeating stride/count pairs. Start
at zero. For each sample update the seed to
`(1664525 * seed + 1013904223) mod 2^32` and subtract 2^31 for the value.
Training used seeds 11–15 and 128 transitions each. Scan, deque and
k=1 cost 28,450, 34,403 and 31,907. Reuse k=1 and try 2, 4, 8, 16 in
order. Choose the lowest checked cost, keeping the first on ties.
Those four cost 30,437, 30,780, 30,538 and 30,869. Freeze **k=2**
before generating seeds 21–26 with 1,024 transitions each. The
samples are held out within a run. The patterns overlap by design
and repeated runs replay these same public inputs.

| Trace | Scan | Deque | k=1 | k=2 | k=2 regret | Switches k=1 → k=2 |
|---|---:|---:|---:|---:|---:|---:|
| Stride 1 | 37946 | 31581 | 34664 | 34673 | 3092 | 1 → 1 |
| Stride 8 | 52282 | 77536 | 57407 | 57407 | 5125 | 0 → 0 |
| Alternating | 45114 | 54505 | 63321 | 50239 | 5125 | 1024 → 0 |
| Blocks of 8 | 45114 | 54507 | 48180 | 48703 | 3589 | 128 → 128 |
| Blocks of 64 | 45114 | 54512 | 46281 | 46347 | 1233 | 16 → 16 |
| Blocks of 512 | 45114 | 54496 | 46049 | 46056 | 942 | 2 → 2 |
| Whole panel | 270684 | 327137 | 295902 | 283425 | 12741 | 1171 → 147 |

Only alternating improved. Delaying the seed hurt all three block
traces. On stride 8, k=2 paid five selector events on each of 1,025
windows and never used the deque.

### Cost boundary and rejection

Each named event costs one unit. Count two shape checks plus each
sample and start per validation, initialization, dispatch, stride
detection, remembering the start, streak update, threshold and change
tests, switches, fallback, invalidation, seeding, reads, comparisons,
expiry tests, pushes, pops, front lookups, discarded entries, cleanup
and each published output. Separately charge the oracle's validation,
15 events per full scan and a length check plus one comparison per
requested output. Reserve the full comparison charge even on mismatch.
One failed private proposal charges rollback, switch, fallback, a
complete fixed scan and another comparison against the retained oracle.
Reject the proposal even when that retry succeeds. A bad retry stops
the row without publication.

Training charges both controls, all five rules including failed attempts
and two generation/ranking events per rule. Of 217,394 events, 97,300
were checking and 10 generation/ranking. The three held-out comparator
replays add 893,723 once. Add 283,425 for the checked proposal. Strict
gain requires beating both the original rule and the best fixed policy
after all charges. With constant per-panel savings s above zero, the
first strict gain is `floor(1111117 / s) + 1` panels assuming identical
repeats with no further search. That gives 90 against k=1 and **no
break-even against scan**. This projection cannot authorize adoption.

The model excludes synthetic input creation, fixture and diagnostic
tests, reporting, interpreter and instrumentation costs. It provides
no wall time, guest instructions, code size, RAM, latency percentiles
or token measurements. No native program, OSS game, program holdout or
second target ran for max8. No Lean proof covers this experiment.
The earlier guest and proof results below concern COUNT_LT 7 only.

### Local checks and handoff

The launcher and `python3 -B self-improvement/smoke.py` passed with
Python 3.14.4. [Tests](max8_checks.py) covered 1,024 binary rows,
signed extremes, duplicate maxima, repeated and backward starts,
divergent suffixes after 18 common requests and 14 invalid rows or
rules including starts −1 and 13. Reversed results preserved the sum
but triggered checked rollback. Reversing the retry also stopped
publication. Injecting the fault into training excluded k=2 and raised
the total. The prior 19 Lean modules compiled and pinned QEMU repeated
32 commits and checksum 4320. The supervisor's full gate remains external.

**Research handoff.** The supplied rolling count evidence motivates
checking reseeding, but subtracting an outgoing bit cannot implement
maximum expiry. Please prove for signed i32 that discarding expired
indices and dominated tails then appending the incoming pair preserves
the eight-value maximum and capacity, including ties. Require a fresh
seed after gaps. No sibling revision was imported. Keep this transform
outside the verified selector until independently checked.

## Earlier rolling stream recovery and terminal refusal in QEMU

2026-12-16. Read the preliminary review, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md), pinned runtime and supplied lane
reports. Independently checked these primary sources before editing.

- [Lean Init.Core, ForInStep and ForIn.forIn](https://lean-lang.org/doc/api/Init/Core)
  describe how `break` produces `done` with the returned state and
  `yield` passes updated state into the next iteration. Make that
  choice explicit in a pure recursion. The old driver kept it in IO.
- [Rust Iterator::try_fold](https://doc.rust-lang.org/core/iter/trait.Iterator.html#method.try_fold)
  requires resumability after error. In the checked i8 sum example,
  adding 100 overflows, two inputs remain and 40 comes next. Lean
  specifies the returned state. Rust's example also distinguishes
  the consumed failure from the untouched tail. Record both, even
  though this row cannot resume after refusal. Neither API establishes
  safe publication or describes guest assembly.

## Recovery across a whole row

[RollReplay](RollReplay.lean) now uses [drive](Roll.lean) for recovery.
It first checks the complete clean schedule against the typed predicate.
The **recovery pass** alone stops early. A relative index arms a low-bit
flip on one window. A private mismatch triggers one original-pair retry
on that frame. The attempt records the computed and delivered values of
both passes. Success seeds the next window. A failed retry returns the
remaining requests immediately and clears the seed.

[RollSpec](RollSpec.lean) indexes faults by position and computes the
published prefix with the independent signed filter. For a double fault
at zero-based index i, take i counts, attempt i+1 jobs and drop i+1
jobs to obtain the suffix. For zero or one flip all counts publish in
order. The event specification shares the stride eligibility rule.
[RollProof](RollProof.lean) proves `resolve_exact` for both private
passes and `drive_exact` by induction for any prior list, valid or
empty seed, scratch sequence, requests and 0–2 flips, requiring a real
target for two flips. `decoded_refusal` gives the exact attempted
requests, remaining jobs and refused state after decoding, including
preservation of reset flags. Rejected checking only the final sum or
adding more schedules. Neither would catch an extra unpublished attempt.

[Python](rolling.py) independently recounts each frame and checks the
Lean seed, pending requests and publications. It compares the seven
event fields from Lean directly with [QEMU](roll_guest.py) after
checking the guest trace against its own expectations. They cover
offset, used stride, both sides of each private pass and publication.
The guest also reports retry and commit totals, instruction deltas
and exit status. Only Lean returns a final seed and pending requests.
The guest emitted no later attempt after refusal. This cannot rule out
unreported reads. Parsing, printing, counters, assembly, caller state,
toolchain, loader and emulator remain outside this proof.

For samples `[6,7,6,7,6,7,6,7,7,6,6]`, starts `[0,1,3]` and generated
period `[1,2,0]`, both boots per case agreed. Indices are zero-based.

| Case | Attempts | Used | First change | Retry | Published | Pending starts | Exit |
|---|---:|---|---|---|---|---|---:|
| Clean | 3 | 0 1 2 | none | none | 4 3 4 | none | 0 |
| One flip at 1 | 3 | 0 1 2 | 3 → 2 | 3 → 3 | 4 3 4 | none | 0 |
| Two at 1 | 2 | 0 1 | 3 → 2 | 3 → 2 | 4 | 3 | 1 |
| Two at 0, reset at 2 | 1 | 0 | 4 → 5 | 4 → 5 | none | 1 3 | 1 |
| Two at 2 | 3 | 0 1 2 | 4 → 5 | 4 → 5 | 4 3 | none | 1 |
| Reset at 2 | 3 | 0 1 0 | none | none | 4 3 4 | none | 0 |

The recovered second window supplied the seed for the final two-step
slide. The middle refusal left request `(3,2,false)` pending. The first
refusal preserved the later reset. All fault and reset images measured
1645 bytes with 5744 reserved. A separate host test rejected 21 altered
compound reports, including a missing attempt, an extra attempt without
publication, the wrong exit and one change per numeric field. The host
refused 14 invalid or unbound updates and a changed ELF. The retained
clean image replayed identically after all faults.

## Decision and integration

**Partial loop. Keep the baseline.** The synthesized schedule cost
4457 guest instructions including training versus 3327 for fixed
one- and two-step rolling. Even removing all 725 training instructions
leaves 3732. Dispatch and mismatched predictions outweighed savings.
Full compact rescan won on gaps. The original CLI retained compact.
No update qualified, no model ran and no persistent state changed.

[Runtime Schedule](../runtime/Schedule.lean) has `slide_exact`,
`slideTwo_exact`, block and reseeding lemmas. Its slide block lemmas
require signed byte inputs and assume a shared middle. This lane
instead derives that overlap from offsets in one immutable signed
RV64 stream. The pinned [console](../runtime/kernel.c) has preset
ROLL 8 policies. It cannot stage the generated period. Only the
disposable caller ran it, with the pinned boot code, linker and emitter.
The sibling reports informed the tests. No sibling revision was imported.

[Host synthesis](rolling.py) observed full-scan guest positions
`0 1 3 11 12 14 23`. It inferred the shortest repeating sequence with
at least two observations of every phase. The result `[1,2,0]` asks for
a one-step slide, a two-step slide and a rescan, repeating from the
first transition. A second profile gave `[2,1]`. An inconsistent short
profile fell back to `[0]`. This composes a fresh order of block calls.
Fixed and adaptive controls are predefined. Rejected enlarging the
single-key cache because even perfect hits previously lost.

The period is internal data. The host accepts 1–4 stride bytes 0–2,
with a length and zero padding to five bytes. Up to seven observed
transitions permit inferring at most three phases. Each of 1–4 rows
has 8–64 signed samples, 1–8 starts in range and fixed test flags.
Reset and fault settings stay outside the proposal. A row occupies
528 read-only bytes. The caller checks every scheduled symbol, frame
bounds and actual displacement. A new row or reset has no seed.
A zero or mismatched prediction runs all eight compact blocks.
A slide calls two or four. A mismatch against eight signed comparisons
triggers one full original-pair retry costing 16 predicate words.
Only a checked result seeds the next window. The caller reserves
544 stack bytes including the trace within the 4096-byte reservation.
No stack peak was measured.

## Schedule binding

[Intent](Intent.lean) fixes the width, signed count and canonical
fixture. The proof covers overlap, subtraction bounds, clean execution,
schedule decoding, byte indexing, repetition and individual recovery.
Lean reads the packed period from stdin and probes for a sixth byte.
Only controls receive expanded hints. Python checks every synthesized
hint, including the suffix. The linker receives the same schedule bytes.
The host checks the linked data and blocks, then rechecks the ELF hash
and binding to runtime pin, policy, source, intent, scratch, fuel, mode,
rows and period before each boot. This assumes trusted local tools and
a private build directory through file open.

The seven-window audit replayed `03 01 02 00 00` with transitions
`[1,2,0,1,2,0]` after initial rescan. It used 720 guest instructions,
1645 B image, 5744 B reserved and 737 ms for the Lean check. Lean
rejected lengths zero and five, symbol three, nonzero padding, truncation
and a trailing null before linking. Periods one and four passed.

## Held out measurements

The [smoke test](smoke.py) froze the schedule before comparing four
eight-window rows. Each corrupted window five and paid one retry.
Both builds per mode agreed on all guest metrics. Fixed adjacent
uses stride one only. Fixed both handles strides one and two. Adaptive
suspends after two consecutive gaps until row end. These are local
comparators with identical checks. The strongest fixed total here
does not establish optimality across other algorithms or guest modes.

| Mode | Image B | Reserved B | Adjacent | Twos | Mixed | Gaps | Total | Host ms | Held model ms |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| Full | 2984 | 7088 | 893 | 893 | 893 | 893 | 3572 | 1271, 1293 | 779, 844 |
| Adjacent | 3072 | 7168 | 717 | 962 | 857 | 962 | 3498 | 1178, 1243 | 728, 752 |
| Both | 3152 | 7248 | 717 | 815 | 819 | 976 | 3327 | 1240, 1253 | 775, 793 |
| Adaptive | 3184 | 7280 | 756 | 854 | 858 | 985 | 3453 | 1233, 1222 | 761, 771 |
| Synthesized | 3229 | 7328 | 903 | 963 | 867 | 999 | 4457 | 2489, 2528 | 789, 809 |

The unchanged Pareto rule requires stable guest costs, no increase on
any of 32 windows, aggregate instructions, peak image or reservation,
one strict gain and both host samples below both samples of each control.
Generated totals add one profile, 1400 B image and 5504 B reserved,
with sequential peak memory. Host samples from the default run include
Lean replay, build, binding, boot and checks. The last column is the
held-out portion spent in `check_model`, including process startup,
Lean replay and host comparisons. Generated adds 1251 ms setup including
756 ms for the profile model and a repeat profile boot. Common proofs,
emitter and separate schedule and fault audits are outside the per-mode samples. Guest intervals
include activation, dispatch, oracle, retry, publication and trace
stores. Boot, UART and final reporting are outside. No latency
distribution, physical performance or OS security claim follows.

Both commands below passed, including 19 Lean import modules with warnings
as errors. The pinned small kernel repeated checksum 4320, 32 commits
and one veto. The default run took 85172 ms inside `run`, including
20407 ms for common proofs and emitter. See [coverage](coverage.json)
for pins and limits. The full verification gate remains external.

**Runtime handoff.** Add a private, bounded staging slot for the five
schedule bytes and one signed row with checked starts. Reject nonzero
padding and a changed unused phase before activation. Bind them to a
fresh job, clear the seed on reset, retain the previous selection until
validation succeeds and expose committed counts, retries and terminal
refusal. Report the attempted count and next request index on refusal.
Replay the middle failure with two attempts, one publication and index
two still pending before another optimization.
Keep host v1 separate. Do not promote this period.

## Result and reproduction

Run from the repository root with Python 3.10+, Lean 4.36.0, clang-21, ld.lld,
llvm-nm, llvm-objcopy and qemu-system-riscv64 10.2.1.

```sh
python3 -B self-improvement/smoke.py
python3 -B self-improvement/smoke.py --app '1:i64:bool:x<7' --threshold 7 --proposal '{"v":1,"task":"count_lt","threshold":7,"plan":["compact","reference"]}' -9223372036854775808 6 7 9223372036854775807
```

Both passed with count 2 and one final publication. The second command
uses a hand-written two-slot example from the published AI harness
handoff. No model ran. Identity, cost and total tokens including
instructions, retries and repairs are unknown. Source bytes alone do
not measure token savings or held-out model success.

- The independent requirement is threshold 7 and 1–64 signed decimal
  i64 samples of at most 19 digits plus optional minus. Omit both for
  the four default samples shown. Unsupported requirements and duplicate
  CLI options exit 2 before boot.
- The app is exactly 14 ASCII bytes. Version 1 declares signed i64 input
  x and Boolean output. Only the one-digit comparison can reach inference.
  The only admitted spelling is shown above. No recursive syntax, effects,
  addresses, permissions, budgets or executable payloads are accepted.
- The optional host plan remains a separate compact UTF-8 JSON object
  up to 512 bytes with exactly the four fields shown. Bound containers
  to one object and one list before JSON decoding. Reject duplicates,
  stale versions and unknowns. Use 1–8 compact or reference symbols,
  repeating from position zero per stream. Only a length and eight padded
  IDs (0 reference, 1 compact) and read-only rows enter the trial image.
  The pinned guest receives neither envelope. Invalid offers retain the
  fixed app and compact selection. Tool failures abort selection.

QEMU virt uses one TCG hart, icount shift zero with sleep off, 32 MiB
RAM, no NIC or BIOS and a 12 s timeout per boot. Other tools have 60 s
per call. Each image plus alignment, BSS and stack must fit 16384 bytes.
The [counter specification](https://docs.riscv.org/reference/isa/v20260120/unpriv/counters.html)
and [QEMU CSR code](https://github.com/qemu/qemu/blob/v10.2.1/target/riscv/csr.c#L1161-L1190)
motivated repeated per-hart instruction deltas.

## Earlier results retained

2026-12-16. [Python struct note 9](https://docs.python.org/3/library/struct.html#format-characters)
documents padding and truncation for `4s`. [in-toto Statement v1](https://github.com/in-toto/attestation/blob/main/spec/v1/statement.md#fields)
matches subjects by digest. Keep host length checks, exact padding and
separate policy binding. Changing the unused third phase to one leaves
all three counts unchanged. The altered request and a substituted ELF
were independently refused. No attestation is issued.

2026-12-16. [SQLite window functions §5](https://sqlite.org/windowfunctions.html#user_defined_aggregate_window_functions)
uses `xInverse` and `xStep` to remove and add contributions.
[PostgreSQL 18 §36.12.1](https://www.postgresql.org/docs/18/xaggr.html#XAGGR-MOVING-AGGREGATES)
allows `minvfunc` to request recomputation. The initial rolling experiment
kept integer updates private and rescanned on missing or mismatched seeds.
Its instruction costs and recovery traces matched this run.

2026-12-15. [PostgreSQL ExecMemoize](https://raw.githubusercontent.com/postgres/postgres/REL_18_STABLE/src/backend/executor/nodeMemoize.c)
marks completed entries. [SQLite auxiliary data](https://sqlite.org/c3ref/get_auxdata.html)
can disappear before reuse. [Memo](Memo.lean) stores one fully checked
key and bit in volatile registers. [Proof](Proof.lean) covers cold and
warm scans, validity, hit masks, eviction and the abstract retry decision.
Across four held-out rows memo lost 6279 to 5312 for compact. Even 64
warm hits lost 916 to 788. Reset changed mask 43 to 42. A bad retained
bit caused one pair retry. A bad retry left two publications totaling 8.
The clean image replayed unchanged. No cross-boot reuse.

2026-12-15. [SQLite fault testing](https://www.sqlite.org/testing.html)
and [Linux fail-nth](https://docs.kernel.org/5.15/fault-injection/fault-injection.html)
informed private sum probes on batch three. The synthesized periodic
plan recovered 2 → 3 with one pair retry to four commits totaling 8.
Another 2 → 3 on retry stopped at two totaling 4. The clean replay
matched. The host rejected nine changed bindings including a changed
SLTI immediate, live scratch, short fuel and stale policy.

2026-12-15. [CEL phases](https://cel.dev/overview/cel-overview) and
[in-toto Statement](https://github.com/in-toto/attestation/blob/main/spec/v1/statement.md)
informed independent type, intent and digest checks. [Stream](Stream.lean)
uses AxiomLang.Raw, infer and expect, checks erasure and builds the Mask.
[Replay](Replay.lean) compares typed and fixed counts. The proofs cover
the exact encodings 930570003325b500 and 13257500 for signed RV64 a0,
arbitrary dead a1 and fresh calls. The pair writes seven to a1 and
uses two predicate words. The single preserves a1 and uses one.
The upstream Meets theorem assumes signed i32. CLI, JSON, synthesis,
compiler tools, effects, security and deployed systems remain outside
the proof. Well-typed eight and malformed inputs were refused.

Positions visited 3,3,3,2,2,1,1,1 times produced five compact followed
by three reference slots. On lengths 4, 17 and 64 with four batches
each, generated cost 8253 including 305 training instructions, supplied
two-slot plan 7840, hot 6217, reference 5622 and compact 5282. Both
proposals lost. The earlier C fixture was retired for file policy.
Its 10062 versus 5330 comparison used a different caller. The current
[guest](guest.py) uses a fixed temporary assembly harness with a 160 B
stack frame. No code from external sources or proposals enters either
caller. All guest tests use disposable emulator fixtures.
