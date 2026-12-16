# OSS Game Bench

## Check ordered writes before a final zero segment

Run from the repository root with Lean 4.36.0 and Python 3.14.4.

```sh
python3 -B cybersprite/smoke.py OrderedZeroChecks ZeroBoundaryChecks WatrisChecks
timeout 10 lean -DwarningAsError=true --run cybersprite/bench/OrderedZero.lean
```

The [Lean example](OrderedZero.lean) takes no inputs. Extra arguments
exit 2 with empty stdout. Success prints ten JSON arrays, one per line.
The first six fields match the [case table](ordered-zero.json). Each of
the last two fields contains a status and the 16 memory bytes, first
with the final write and then without it. The smoke test checks these
against Python writes and the table's expected status and differing
addresses. It limits each Lean invocation to ten seconds.

Start with all zeros except for the specified initial value at byte 7.
Apply two active writes in order, each at offset 0–17 with 0–5 bytes.
A span extending beyond 16 traps before writing anything from that
segment. Stop immediately and retain earlier writes. The candidate
sets [4,8) to zero. Require successful completion on both paths and
identical memory. This tests initialization semantics only. Even a
positive row grants no authority to elide overlapping segments.

The general proof allows arbitrary prior payloads. Its Watris corollary
uses the ranges in the case table and a fresh zero page. The optional
pinned replay checks the three fixed headers separately. The synthetic
tests require no game files, Wasm execution or sibling checkout.

## Check empty active segment boundaries

Run the independent fixtures from the repository root with Lean 4.36.0
and Python 3. No game files or sibling modules are required.

```sh
python3 -B cybersprite/smoke.py ZeroBoundaryChecks
timeout 10 lean -DwarningAsError=true --run cybersprite/bench/ZeroBoundary.lean 1001011000
```

The [Lean exporter](ZeroBoundary.lean) accepts only the ten expected
eligibility bits as one argument. A mismatch exits 2 before emitting
rows. Success prints ten lines for the supervisor's cases mode. Each
contains eight space-separated decimal fields in the range 0–32.
The first four give prior offset, prior length, final offset and final
length in bytes. The four bits indicate zero payload, explicit fresh
memory contract, zero host bytes and an index use, in that order.

The [fixture](zero-boundary.json) fixes memory at 16 bytes. Each list
of fives gives the addresses containing 5, with all other bytes zero.
The gate bounds each Lean call to ten seconds and compares the rows,
decisions, completion or trap and both memory images. These are synthetic
initialization cases. No Wasm module is created or executed by this test.

## Replay four pinned Watris builds

From the repository root, set `SLOPROVE_WASM_FIXTURES` to the supplied
read-only directory. With no override the launcher tries the supervisor's
default fixture directory. Tested on Linux, Python 3.14.4 and Node 26.13.1.

```sh
python3 -B cybersprite/bench/watris.py --fresh-zero
python3 -B cybersprite/smoke.py WatrisChecks
```

The [launcher](watris.py) emits one [sloprove-wasm-v1 record](watris.json)
on success. Missing or extra options exit 2. Unavailable files, wrong pins,
traps, deadlines and comparison failures exit 1 with empty stdout. There
is no stdin data format, generic module argument or output file. The gate
checks two launches against the entire record. Only the upstream test can
skip when the default directory is absent and no override was given.

| File | Bytes | Saved vs original | Build |
| --- | ---: | ---: | --- |
| original.wasm | 2987 | 0 | Clang baseline |
| pilot.wasm | 2708 | 279 | elide-zero-active-v1 |
| normal.wasm | 2980 | 7 | Binaryen -Oz |
| binaryen.wasm | 2699 | 288 | Binaryen -Oz with zero-filled memory |

### What the replay checks

- One foreground Node child has a 10 s deadline and 64 MiB V8 old-space
  limit. The latter leaves native memory and other heap spaces outside
  that cap. Node read permissions cover the [host](watris-host.mjs) and
  four named files. Check all four lengths and SHA-256 pins before compiling
  any bytes. Use the same buffers for compilation. Require exactly the six
  listed functions and one memory from `env`, with `start` and `update`
  as the only exports. The pins bind signatures and module internals.
- The [two 96-frame schedules](watris.mjs) use separate fresh, fixed
  65,536-byte memories and separate in-memory disks seeded with little-endian
  1. Write only gamepad one at 0x16 before each update. Idle always writes
  zero. Active uses 47 nonzero masks then holds button one for 49 frames.
  This development sequence was selected and shortened to exercise a save.
- Compare all memory bytes, ordered calls and disk contents directly at
  instantiation, after start and after each update. Each interval permits
  256 calls. Record `rect`, `blit` and `text` arguments, palette and draw
  colors at call time. Snapshot all packed sprite bytes (1 or 2 bits per
  pixel, dimensions 1–160) and terminated strings (256 bytes including
  the terminator). Capture all four `tone` arguments. Record `diskr` and
  `diskw` arguments, transferred bytes and return lengths. Writes replace
  up to 1,024 bytes. Reject invalid spans. See the [function reference](https://wasm4.org/docs/reference/functions/)
  and [memory map](https://wasm4.org/docs/reference/memory/).
- SHA-256 summaries cover raw gamepad bytes, consecutive complete pages
  and the ordered JSON call arrays with one LF per checkpoint. Only the
  summaries leave the shim. Count changes since start in [6800,7072)
  and compare the two final 200-byte boards at [6832,7032). These offsets
  depend on this build. The other three modules must match the original
  at every checkpoint. No graphics, audio synthesis, persistent storage,
  internal globals inspection, timing or general equivalence proof.
- A separate counterexample instantiates all four modules with byte 6800
  set to 1. The original and ordinary Binaryen restore 0. The other two
  leave 1. Never call the exports in this control. Never accept nonzero
  memory for a successful replay.

### Fixture provenance

The [Watris sources](https://github.com/aduros/wasm4/tree/a79314df03c7c859239f81a3958152c09c3aeaf9/examples/watris/src)
are pinned at `a79314df03c7c859239f81a3958152c09c3aeaf9`. Keep the
[upstream license](https://github.com/aduros/wasm4/blob/a79314df03c7c859239f81a3958152c09c3aeaf9/LICENSE.txt)
with the local inputs. Full module digests are in the checked JSON.
The supervisor records Clang 20 and Binaryen 119 with these build commands.
This replay uses prebuilt files and never invokes the build tools.

```text
clang --target=wasm32 -ffreestanding -nostdlib -DNDEBUG -Oz -flto main.c utils.c -Wl,-zstack-size=1024,--no-entry,--import-memory,--initial-memory=65536,--max-memory=65536,--global-base=6560,--strip-all,--gc-sections,--lto-O3 -o original.wasm
wasm-opt -Oz --strip-producers original.wasm -o normal.wasm
wasm-opt -Oz --zero-filled-memory --strip-producers original.wasm -o binaryen.wasm
```

For the exact original digest, the pilot removes file bytes [2633,2912)
and changes the data section at byte 2391 from length 518 and count 3 to
length 239 and count 2. All other bytes match. The omitted last entry
targets memory 0 at 6800 with 272 zeros. The two earlier writes end at
6729 and 6792 exclusive. The range fits one page. These facts are specific
to the pins. An optimizer must independently preserve traps, earlier
writes and segment references. This lane supplies no transformation.

## Check the SuperTuxKart 1.5 frame sample

Run from the repository root with Python 3 and its standard library.
The [adapter](supertuxkart.py) reads a [synthetic profile](supertuxkart-synthetic.json)
or an explicit skip record. It never launches a game.

```sh
python3 -B cybersprite/bench/supertuxkart.py < cybersprite/bench/supertuxkart-synthetic.json
printf '%s' '{"source":"unavailable"}' | python3 -B cybersprite/bench/supertuxkart.py
```

The first command returns `fixture` with 100 positive frames, 1,701 ms
total, 2 slow frames at 60 FPS, p99 of 33,000 µs and maximum of 100,000 µs
in `diagnostics`. The second returns `skipped`. Both exit 0. Invalid
records exit 2 with `failed` and no statistics. Every report uses
`sloprove-bench-v1`, workload `supertuxkart-frames-v1`, variant
`reference`, `correct=null`, `comparable=false` and `metrics={}`.
These CPU timings say nothing about simulation correctness.

### Synthetic input and limits

Pass no arguments. Supply one UTF-8 JSON object on stdin up to 1,048,576
bytes including whitespace. The reader stops at one extra byte. Match the
sample's keys, types, version, replay name, punctuation and spacing exactly.
Duplicate or extra keys, nonzero exit codes and recorded inputs fail.
The fixture models selected fields of the [1.5 profiler CSV files](https://raw.githubusercontent.com/supertuxkart/stk-code/1.5/src/utils/profiler.cpp).
The marker order and values are invented. This restricted format does
not accept arbitrary CSV files.

- `cpu_0` holds a header and 2–59,999 rows of two canonical unsigned
  decimal microsecond durations. Omit line terminators and trailing
  spaces. The first marker covers the frame. The second may not exceed
  it and contributes nothing to the sum. Require one initial zero row
  followed by positive frame durations. Reject durations or totals
  above 2,147,483,647 µs.
- `perf_totals` holds the separate report's header and totals line.
  Check the positive count and truncate the sum to whole milliseconds
  once. `perf_slow` holds the first two fields through the second comma
  of the report's 60 FPS row. Count durations strictly above 16,666 µs.
- Only after all checks pass, sort the positive durations and take
  ascending rank `ceil(99 × n / 100)` starting at one. This
  [inverse empirical CDF](https://numpy.org/doc/stable/reference/generated/numpy.quantile.html)
  uses no interpolation. For fewer than 100 frames p99 equals the maximum.

### External prerequisites and provenance

An external run needs a separate graphical SuperTuxKart 1.5 installation,
matching assets including `benchmark_black_forest.replay`, a supported
graphics driver and writable configuration storage. The [1.5 benchmark
mode](https://raw.githubusercontent.com/supertuxkart/stk-code/1.5/src/main.cpp)
saves reports and exits. The [profiler source](https://raw.githubusercontent.com/supertuxkart/stk-code/1.5/src/utils/profiler.cpp)
carries GPL v3 or later. [Artwork licensing](https://www.supertuxkart.net/Licensing)
varies by component. Check the separate asset and replay notices. No
engine, assets, native capture or replay content is bundled.

Keep this entire game out of tuning. Before any held-out run, freeze the
build, replay and asset digests, target, driver, graphics settings, frame
cap, repetition policy and reporting rules. Supervisor verification must
check completion, lack of buffer wrap and common origin of both files.
Their aggregates cannot establish completeness or identify a unique
frame distribution. CPU markers do not measure display presentation.
No native score, L0–L4 transformation or cost comparison is supported.

## Check the 0 A.D. nonvisual replay sample

Run these offline examples from the repository root with Python 3
and its standard library. The first checks [synthetic diagnostics](replay-synthetic.json)
against a [separate frozen manifest](replay-reference.json). The second
reports an unavailable engine.

```sh
python3 -B cybersprite/bench/replay.py < cybersprite/bench/replay-synthetic.json
printf '%s' '{"source":"unavailable"}' | python3 -B cybersprite/bench/replay.py
```

Expect one `sloprove-bench-v1` report for `0ad-replay-v1`, variant
`reference`. The sample covers turns 0 through 40 with full checks at
0, 19 and 39 plus a separate final state. All hashes, mod versions and
the revision are invented. No engine, game data or replay file is needed.

| Evidence | Exit | Status | Correct |
| --- | ---: | --- | --- |
| All scheduled hashes and final state agree | 0 | fixture | true |
| Exact unavailable record | 0 | skipped | null |
| Complete record with a differing hash | 1 | failed | false |
| Incomplete, malformed, different configuration or abnormal exit | 2 | failed | null |

### Diagnostic format and bounds

Use one UTF-8 JSON object on stdin, at most 262,144 bytes including
whitespace. The separate manifest is limited to 32,768 bytes. File reads
stop at the respective limit plus one. Match the keys and types in the
samples exactly. Duplicate keys and extra fields fail. The CLI accepts
no arguments and uses only the adjacent synthetic reference.

- Bind the exact engine revision, ordered `name@version` mods, source
  and lowercase SHA-256 of the complete original `commands.txt` bytes.
  The CLI cannot verify these declarations. Require integer exit code 0.
- Keep every turn, hash and final diagnostic in emission order, one string
  per line without line terminators. Exclude unrelated logging. This
  profile allows 1–8,192 consecutive turns from zero with one constant
  positive unsigned 32-bit turn length. Require at least one full check.
- Use exact `Turn N (L)...` markers. Match each scheduled marker with the
  immediately following `hash ok (H)` or `hash MISMATCH (H != R)` line.
  H is the computed hash. R must equal the frozen replay value and differ
  from H. Quick hashes, extra checks and inconsistent mismatch messages
  invalidate the record. End with exactly one `# Final state: H` line.
  All state hashes use 32 lowercase hex digits in this profile.
- A complete disagreement identifies the first differing checkpoint
  or the final state. Malformed evidence anywhere takes priority.
  Only success returns the checked turns and final hash. All reports
  have empty metrics.

### External capture prerequisites and provenance

1. A separate installation needs a pinned Pyrogenesis build, matching
   data and mods, and a public replay with full checks. Use the
   [nonvisual replay mode](https://raw.githubusercontent.com/0ad/0ad/master/binaries/system/readme.txt)
   with full tests enabled and quick tests disabled. Confirm version,
   mod compatibility, digest, complete diagnostics and clean exit
   outside this parser. Refuse incompatible mods or replay errors
   before normalization. Keep raw logs and commands out of the lane.
2. Have the supervisor independently verify and freeze the reference
   before evaluating a capture. Use logged turn numbers at actual full
   checks and the independently observed final state. Never derive the
   reference from a candidate. For this separate caller interface,
   `replay.check(raw, reference=manifest_bytes)` takes two UTF-8 JSON
   byte strings with matching `source` set to `recorded`. This remains
   a fixture comparison. The parser cannot authenticate either input.
3. [Engine replay code](https://raw.githubusercontent.com/0ad/0ad/master/source/ps/Replay.cpp)
   carries GPL v2 or later. [Release 28 artwork](https://play0ad.com/new-release-0-a-d-release-28-boiorix/)
   uses CC BY-SA 3.0. Check separate mod and replay permissions for
   any external capture. No engine source, artwork or replay is bundled.

The [state serializer](https://raw.githubusercontent.com/0ad/0ad/master/source/simulation2/system/ComponentManagerSerialization.cpp)
omits local entities. Agreement only covers the reported hashes at
selected points. No rendering statistics, execution cost, L0–L4
transform or formal simulation equivalence is established.

## Check the public Stockfish sample

From the repository root, use Python 3 with its standard library. Tested
on Python 3.14.4. No engine, network files or external packages are
required for this offline parser.

```sh
python3 -B cybersprite/bench/stockfish.py < cybersprite/bench/synthetic.json
```

The [synthetic sample](synthetic.json) contains the complete position
strings. Expect one `sloprove-bench-v1` report for `stockfish-perft-v1`
with `status=fixture`, `correct=true`, the following ordered counts and
empty `metrics`. Counts describe legal move sequences at a given depth.

| Standard chess position | Depth | Nodes |
| --- | ---: | ---: |
| Start | 7 | 3,195,901,860 |
| Kiwipete | 5 | 193,690,690 |
| Rook endgame | 7 | 178,633,661 |

To report that no engine ran, use the explicit skip record.

```sh
printf '%s' '{"source":"unavailable"}' | python3 -B cybersprite/bench/stockfish.py
```

### Input contract

Supply one UTF-8 JSON object on stdin, at most 4,096 bytes including
whitespace. The parser reads at most 4,097 bytes. Use the exact keys and
types in the sample, with no duplicates or extra fields. A recorded
summary uses `source` set to `recorded`. This is a provenance declaration.
The parser cannot authenticate it or the executable.

For an external capture use a single Stockfish 17.1 session. Record
`engine` from the UCI `id name` value, request `Threads` 1 and
`UCI_Chess960` false and keep them fixed. For each case, preserve the
argument to `position` literally, including the four-field FENs, and
the integer depth from `go perft`. Keep exactly one complete
[`Nodes searched:` summary](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/src/uci.cpp)
per case, removing only the line terminator. Use one space before a
canonical unsigned 64-bit ASCII decimal. Exclude move breakdowns and
diagnostics. A collector must reject missing or multiple summaries before
normalization and record a clean exit after `quit`. The parser checks
only what remains in the supplied record.

| Input | Exit | Status | Correct |
| --- | ---: | --- | --- |
| All three totals match | 0 | fixture | true |
| Only the explicit skip record | 0 | skipped | null |
| Well-formed record with wrong total | 1 | failed | false |
| Empty, incomplete, wrong settings, abnormal exit or malformed | 2 | failed | null |

Only success includes case results. Failure indices are zero-based.
Recorded summaries also stay at fixture status. No engine is launched,
no timing is collected and no L0–L4 transformation is supported.

### Prerequisites and provenance

- **External execution** requires a separately installed
  [Stockfish 17.1](https://github.com/official-stockfish/Stockfish/releases/tag/sf_17.1)
  for the target with both NNUE networks available.
  [Engine::perft](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/src/engine.cpp)
  checks `EvalFile` and `EvalFileSmall` through `verify_networks()`.
- **Reference data** comes from [the release regression cases](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/tests/perft.sh)
  cross-checked against [chess-library tests](https://raw.githubusercontent.com/Disservin/chess-library/master/tests/perft.cpp).
  The sample was assembled from public facts. No observed run is included.
- **Source licensing** is [GPL v3 or later for Stockfish source](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/src/engine.cpp).
  No upstream code or executable is bundled.
- **Assets and data** are separate. No game assets or weights are supplied.
  The [release acknowledgments](https://github.com/official-stockfish/Stockfish/blob/sf_17.1/README.md#acknowledgements)
  identify ODbL training data. That statement alone does not establish
  the license of a network file.

## Evaluation split

The synthetic replay and three public positions are development inputs. Reserve unseen chess
positions, new replay inputs and a separate target until the protocol and
parameters are frozen. Reserve all of SuperTuxKart from tuning.
Keep rendering frame times and external scores separate from simulation
correctness and the public max8 integration fixture.
