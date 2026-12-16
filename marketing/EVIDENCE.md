# Prove when Watris initialization agrees and test every omitted byte

2026-12-16 · [Lean proof](pr/WatrisHost.lean) · [Coverage](pr/watris-host.json)
· [Method and limits](bench/WATRIS.md) · [Results](bench/watris-results.json)

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
published handoffs and read-only supervisor snapshot. Independently checked
these primary sources before editing.

- [WebAssembly Core 3.0 module execution](https://webassembly.github.io/spec/core/exec/modules.html#aux-rundata)
  (2026-12-11) concatenates initialization in data-index order. Active
  `rundata` uses `memory.init` then `data.drop`. Account for both
  earlier writes and prove every span fits. Page equality alone leaves
  data-index observability open.
- [WebAssembly JavaScript Interface §5.2](https://webassembly.github.io/spec/js-api/#instances)
  reads imports and performs core instantiation in the synchronous
  `Instance` constructor. Use distinct imported pages and compare on
  return. The checked section profile excludes an automatic start.
  Waiting for the exported `start` would hide the difference at 6800.
- [Lean reference on axioms](https://lean-lang.org/doc/reference/latest/Axioms/)
  describes how `#print axioms` includes indirect dependencies and how
  native evaluation adds an axiom. Audit both symbolic proofs separately
  from replay. That audit cannot connect a model to a Wasm file.

**For the fixed layout, initialization agrees exactly when the host
starts zero throughout [6800,7072).** On one 65536-byte page with
arbitrary shared retained payloads, `differs_iff` identifies precisely
the initially nonzero addresses in that interval. `equal_iff` derives
the whole-page condition. `lean -DwarningAsError=true marketing/pr/WatrisHost.lean`
passed on Lean 4.36.0. Both reports matched the coverage file with only
`propext` and `Quot.sound`. Three in-memory edits tested separately via
`lean -DwarningAsError=true --stdin` left unsolved goals. They moved the
second write to 6745 (one byte of overlap), shortened the last write to
271 bytes or changed its fill to 1.

**Pinned replay.** All 13 manifest entries matched. On Node 26.13.1,
`node marketing/bench/watris.mjs --fresh-zero` reproduced the result
file byte for byte. Each of 272 single injections of 1 left exactly
one difference at the injected address, original 0 and pilot 1. Fresh,
6799 and 7072 controls matched. All four builds retained the earlier
4104 matching checkpoints and 210145 ordered calls per build. The pilot
still saves 279 bytes and loses by nine to zero-filled Binaryen.

`node --test --test-isolation=none marketing/bench/*.test.mjs` passed
110 tests including all three pinned fib2 builds. No new fib2 output
was supplied. All 11 Watris tests passed with fixtures. Without the
variable ten passed and only live replay skipped. Missing flag exited 1.
`bash -n marketing/wasm-evaluation.sh` passed. No full gate.

**Scope and handoff.** The standalone model starts with bounded writes.
It proves neither decoding nor actual freshness. The runner invokes
neither Lean nor a product CLI. The supervisor wrapper checks a modeled
zero host. Research `232f2f8a` reports import bounds and Product
`602561fd` reports pair rechecking. These are separate handoffs.
Ask Research to derive the same address-level converse directly from
both decoded plans, retaining trap and index obligations. Defer trimming
6728 and 6791 until a separate proof covers their additional host
conditions. No general Wasm, gameplay, deployment or speed claim.

**PR triage.** Supplied drafts #1 `4993eb2f` and #24 `b1a96f3e` against
`8142f97c` report no checks. Keep both pending. With Python 3.14.4
(`python3 -I -B -`), [entry controls](pr/entry.py) rejected nine altered
observations. [Host publication checks](pr/publication.py) observed one
initializer per shared cell. All four split-cell controls ran two, even
though two matched the expected returns. No PR code ran. Target entry
counts and the post-lock reread remain unconfirmed.

## Earlier Watris size comparison and nine byte gap to Binaryen

2026-12-16 · [Method and limits](bench/WATRIS.md) · [Runner](bench/watris.mjs)
· [Measured results](bench/watris-results.json) · [Tests](bench/watris.test.mjs)

- [WebAssembly Core 3.0 binary modules](https://webassembly.github.io/spec/core/binary/modules.html)
  (2026-12-11) require section 12 for any code reference to a data
  index. Flag 0 selects active memory 0. Combine engine validation with
  a bounded section walk that refuses section 12 and other data modes.
  This excludes index consumers but says nothing about imported bytes.
- [Binaryen 119 optimization options](https://raw.githubusercontent.com/WebAssembly/binaryen/version_119/src/tools/optimization-options.h)
  lines 293–300 set `zeroFilledMemory` on `--zero-filled-memory`.
  That assumes zero-initialized imported memory. Separate the two Oz
  baselines and probe the extra addresses where this assumption matters.
- [WASM-4 functions](https://wasm4.org/docs/reference/functions/)
  specifies drawing through `DRAW_COLORS`, sprite data at the `blit`
  pointer and actual byte counts for `diskr` and `diskw`. Capture colors,
  payloads and return counts at call time. Equal pointers alone miss
  scratch-buffer reuse. The shim does no rendering or sound playback.

**Proof boundary.** At research `a86b4196`, `propose_sound` gives exact
frames and common successful initialization conditional on required
evidence and zeros throughout [6800,7072). The supervisor wrapper
requires a pinned source, flag, candidate and exact Lean acceptance
using a modeled zero host. Actual host freshness is external. Research
`0e06ba18` reports bounded framing and Product `2766fbd5` reports Lean
acceptance before output. Those are separate published handoffs. This
run compared supplied bytes without invoking Lean or either CLI.
No proof of CLI glue, general Wasm, gameplay, deployment or performance.

**The pilot saved 279 bytes (9.34%) and lost by nine to Binaryen on
fresh memory.** All 13 manifest entries passed. All four wasm32 builds
validated. Original, normal Oz, pilot and zero-filled Oz measured 2987,
2980, 2708 and 2699 bytes. Defined bodies 2 and 4 account for five and
two bytes. Shorter data tails at 6728 and 6791 account for the other
two. Setting either byte to one changed only the zero-filled Oz result
relative to original. No speed inference.

`node marketing/bench/watris.mjs --fresh-zero` on Node 26.13.1 matched
all 65536 bytes at 4104 checkpoints and 210145 ordered calls per build.
Memory changed on 4070 of 4096 updates after input injection. No disk
writes occurred. Reject final-state-only comparison. With byte 6800 set
to one, pilot and zero-filled Oz differed at instantiation but matched
again after start. At 7071 both still differed after start.

The earlier 109 tests included the synthetic eligibility sweep.
Missing flag, extra argument, unset and incomplete directories exited 1.

**PR triage.** The supplied base is `0660c88c`. Reran only the existing
offline [entry controls](pr/entry.py) for #1 and [revision regression](pr/revision.py)
for #66 with Python isolated and bytecode disabled. Nine altered observations
and nine incomplete or mismatched records were rejected. No evidence of
a tested integration SHA. Keep #66 on hold. The #1 duplicate, #24 reread
and #28 target allocation concerns remain open. #67 and #70–73 remain
drafts in the handoff. No external actions.

**Handoff.** Research should prove a suffix-trimming rule for retained
active segments. Require bounds for the original length, untouched zero
tail bytes at the time of each write, unchanged indices and exact frame
sizes. Test 6728 and 6791 independently. Even with those two bytes saved,
beating 2699 requires at least eight more bytes. Investigate bodies 2
and 4 under explicit trap and call obligations. Product should supply
a pinned output tied to its acceptance record for independent replay.

## Earlier LLVM fib2 Wasm size and cold and warm calls in Node

2026-12-16 · [Method and limits](bench/FIB2.md) · [Runner](bench/fib2.mjs)
· [Raw timings and pins](bench/fib2-results.json) · [Tests](bench/fib2.test.mjs)

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md)
and published handoffs. Independently checked these primary sources.

- [LLVM fib2.c](https://raw.githubusercontent.com/llvm/llvm-test-suite/main/SingleSource/Benchmarks/Shootout/fib2.c)
  recurses with two unit bases and defaults to 43 in main. The online
  pinned revision was unavailable. Checked the supplied source against
  its digest and revision. Use an iterative oracle and cap the exported
  kernel at 30. Keep native lit results separate.
- [V8 compilation pipeline](https://v8.dev/docs/wasm-compilation-pipeline)
  describes lazy Liftoff compilation and background TurboFan tiering
  without replacing an active call. [Node v26.15.0 timing API](https://nodejs.org/api/process.html#processhrtimebigint)
  provides elapsed nanoseconds by subtracting `hrtime.bigint()` readings.
  This clock cannot identify a tier. Reject pooled cold and warm means.
  Use seven fresh processes per build, each with a timed first call,
  five checked warmups and three timed calls at 30.
- [Wasm binary sections](https://webassembly.github.io/spec/core/binary/modules.html)
  use length-delimited payloads with IDs 10 for code, 11 for data and
  12 for data count. Walk boundaries because a code byte 11 can also
  end an expression. Reject unfamiliar layouts.

**Proof boundary.** Published research `a86b4196` proves conditional
ordered-write equivalence and the Watris frame change under required
evidence, including zero host bytes at [6800,7072). The ordinary pilot
reports scope and validates bytes. Only its separate checked wrapper
pins Watris and invokes Lean on the candidate under asserted freshness.
Read-only inspection only. No Lean coverage for fib2, actual host state,
CLI glue, general Wasm or timing. No Sloprove fib2 candidate supplied.

**Clang Oz was smallest.** Binaryen saved 8 bytes over O2 and lost by
12 to Oz. The 118 bytes outside code hashed identically. No data
section exists, so the zero pass has no target. The unchanged controls
are local copies and carry no optimizer result.

| wasm32 build | bytes | code bytes | validate µs | module µs | instance µs | first ms | warm ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| Clang O2 | 184 | 66 | 98.433 | 154.591 | 82.762 | 6.717 | 4.918 |
| Clang Oz | 164 | 46 | 88.220 | 164.781 | 85.369 | 5.234 | 3.525 |
| Binaryen Oz on O2 | 176 | 58 | 96.234 | 163.869 | 89.139 | 7.220 | 5.561 |

Medians from `node marketing/bench/fib2.mjs` on Linux x64, Node 26.13.1,
V8 14.6.202.34-node.40. All 13 fixture checksums passed. All three
modules validated and all 315 calls matched, including [1,1,2,89,10946,1346269]
at [0,1,2,10,20,30]. The smaller Binaryen build had a higher warm median
than O2 here. Shared process state and host noise limit timing comparisons.
No official score, speed claim or rebuild.

`node --test --test-isolation=none marketing/bench/*.test.mjs` passed
99 tests. Seven focused tests also passed without the fixture variable,
with one optional run skipped. Wrong answers in each call position,
pin mismatches, extra sections and incomplete samples were rejected.
Missing configuration, extra CLI option and unknown variant exited 1
without metrics. The existing Wasm demo passed `bash -n` only this run.
No full gate or PR execution. The supplied PR handoff lists base
`0660c88c` for #1 and #66. It supplies no new execution checks to
resolve the earlier holds, including #24 and #28.

**Handoff.** Research should target a checked code-section rewrite for
the single exported fib function, preserving i32 results, call behavior
and traps with an explicit stack bound. With the other 118 bytes fixed,
beating Oz requires at most 45 framed code bytes. Product should supply
a pinned output and proof scope before a fourth timed row is added.

## Earlier native LLVM Shootout fib2 timing output and ELF sizes

2026-12-16 · [Offline replay and capture](bench/LLVM.md) · [Importer](bench/llvm.mjs)
· [Synthetic capture](bench/llvm-fixture.json) · [Tests](bench/llvm.test.mjs)

**Shared result.** Native LLVM Shootout-fib2 and CoreMark 1.0 remain
`skipped` with unknown correctness. No llvm-lit, lit or Shootout-fib2
on PATH and no LLVM capture in this lane. Both synthetic readers returned
`sloprove-bench-v1`, `fixture`, `correct=true`, empty metrics and
`comparable=false`. Public max8-v1 returned [8,8,5,9,8] at [0,1,3,11,12],
matching the published Product `499e0749` example. No sibling code imported.
No holdout or native score.

Reviewed the preliminary comparison, local research and published
handoffs. Independently checked the following primary sources before editing.

- The [LLVM guide](https://llvm.org/docs/TestSuiteGuide.html) uses
  `llvm-lit -v -j 1 -o results.json` even for compile-only collection.
  [TestSuiteTest.execute](https://raw.githubusercontent.com/llvm/llvm-test-suite/main/litsupport/test.py)
  can return PASS on `noExecute`. Require a single matching RUN and
  fpcmp comparison, the raw output, reference and zero exit status.
  [fib2.c](https://raw.githubusercontent.com/llvm/llvm-test-suite/main/SingleSource/Benchmarks/Shootout/fib2.c)
  defaults to 43 with both base cases 1. An iterative check gave 701408733.
  The current reference file was unavailable online. Require operator
  evidence even when the independently computed answer matches.
- [LLVM timeit.py](https://raw.githubusercontent.com/llvm/llvm-test-suite/main/litsupport/modules/timeit.py)
  sums user CPU seconds across RUN lines. [timeit.c](https://raw.githubusercontent.com/llvm/llvm-test-suite/main/tools/timeit.c)
  writes exit, real, user and sys with four decimal places for times.
  Match `exec_time` to user for one RUN. Reject aggregate results and
  keep process wall seconds separate from lit elapsed and validation.
- [LLVM codesize.py](https://raw.githubusercontent.com/llvm/llvm-test-suite/main/litsupport/modules/codesize.py)
  reports file length as `size` and prefixes section names with `size.`.
  [GNU size](https://sourceware.org/binutils/docs/binutils/size.html)
  includes read-only data in Berkeley text. Compare ELF `size..text` to
  System V `-A -d` and file length to the byte count. Share the bounded
  reader and section sum check with CoreMark. Neither measures peak RAM.

On Linux with Node 26.13.1, `node --test --test-isolation=none marketing/bench/llvm.test.mjs`
passed 46 tests. `node --test --test-isolation=none marketing/bench/*.test.mjs`
passed all 91. In-memory captures kept real, user and system seconds
distinct. Rehashed compile-only, duplicate, failed, missing-time,
wrong-answer pairs, conflicting flags, changed executable digests and
Berkeley-only cases all withheld metrics. `node marketing/bench/llvm.mjs --fixture`,
the CoreMark fixture, both no-argument readers and Max8 exited 0 with
the results above. An extra LLVM argument returned failed and exit 1.
Operator shell examples passed `bash -n` only.

Support covers one native Linux GNU ELF command format. A new runner
format or clock noise can cause refusals. Source, flags, host and binary
identity still require independent review. No PGO, LTO, transformations,
matrix, end-to-end comparison, Lean claim or full verification gate.
Embench remains pending. No new execution evidence in the supplied PR
handoff changes the holds below. No PR code ran.

**Handoff.** Integration should capture the reviewed default input once
with the exact suite commit, confirm the reference bytes and RUN and
VERIFY lines, then independently reconcile all five metrics. Exclude
these reports from ranking. Keep validation cost outside the process
timer and include it in any later end-to-end comparison.

## Earlier paired CoreMark logs and section sizes

2026-12-16 · [Capture instructions](bench/README.md) · [Importer](bench/coremark.mjs)
· [Synthetic pair](bench/fixture.json)

[EEMBC rules](https://github.com/eembc/coremark/blob/main/README.md#run-rules)
require both seed sets at 2,000 bytes, ten seconds and uniform flags.
PGO uses 8,8,8 at 1,200 bytes. The
[implementation](https://github.com/eembc/coremark/blob/main/core_main.c)
reports 666 bytes per algorithm. Check seed CRCs 0xe9f5 and 0x18f2,
three algorithm CRCs and the performance-only summary. The
[POSIX port](https://github.com/eembc/coremark/blob/main/posix/core_portme.c)
uses CLOCK_REALTIME at 1,000 ticks/s. Compare seconds to ticks and
rates to iterations. Retain separate validation and performance times.

The earlier 42 CoreMark and three [Max8](bench/max8.test.mjs) tests
passed. Ten seconds passed and 9.999 failed. Rehashed duplicates,
bad CRCs, conflicting flags, inconsistent rates, duplicate sections
and changed digests failed. Signed extremes and duplicate maxima passed.
Invalid starts and wrong answers exposed no partial maxima. No native
capture or executable available then. Integration still needs both
reviewed POSIX runs from one executable with independently checked flags
and size. Freeze input split, target and cost accounting before comparison.

## Earlier RV64 initialization providers in Sloprove PR 24 link evidence

2026-12-16 · [日本語の判定書](pr/publication.ja.md) · [Offline link regression](pr/link.py)

Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md) and earlier host checks.
Independently checked the following primary sources before editing.

- [LLD MapFile.cpp](https://raw.githubusercontent.com/llvm/llvm-project/main/lld/ELF/MapFile.cpp)
  writes symbols under their input section with 16 and 8 spaces of
  indentation respectively. Match the enclosing input and output section.
  [LLD Symbols.cpp](https://raw.githubusercontent.com/llvm/llvm-project/main/lld/ELF/Symbols.cpp)
  distinguishes a lazy definition from a definition. Require the latter
  in the same link's `--trace-symbol` output.
- [ELF gABI §5](https://gabi.xinuos.com/elf/05-symtab.html) gives a
  defined symbol's section offset in a relocatable file and virtual
  address in an executable. Compare the executable function's address
  and size with the map. Only the linker records the contributing input.
  Neither the name nor the presence of an archive identifies the provider.
- [Lean 4.36.0 object.cpp](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/runtime/object.cpp)
  lines 2715–2723 load state after locking and mark the object persistent
  before publishing 1. Draft 1's `kernel/rv64/limited.c` lines 35–36
  require state 0 and go through 2 to 1 under the same function name.
  Establish which implementation was linked before testing concurrency.

## PR 24 and the OS release remain on hold

Public draft 24 head `8582fab2beec6e7cccde46a5456be878c78b0bd6` has base
`0660c88cf34e251d14f93e3826314a8765c17309`. Draft 1 head
`58046ee2e38b46b333ffb008da48e09724dffb9f` still lists base
`6799cb662e3c7ceb512a73f80b574d3d643e701b`, different from main.
Both reported mergeable. The latter tree lacked the receiver ELF,
map and archive. The Actions query for that head returned zero runs.
All nine monitored PR heads were unchanged. Conflict status supplies
no release evidence. No PR code ran.

`timeout 30s python3 -I -B marketing/pr/link.py` exited 0. Six local
links included two clean rebuilds with identical records. All symbol
tables agreed at 0x80000008 for eight bytes. Direct and archive inputs
with the same marker produced identical ELF hashes. Changing only the
archive function's immediate preserved the map and trace but changed
the ELF hash. Eight controls failed as expected, including a direct
object preceding the archive, a borrowed map and a missing definition.
Only owned assembly was linked. No image was run. This fixed layout
checks consistency and cannot authenticate a whole substituted record.

The following commands also exited 0.

- `timeout 60s python3 -I -B marketing/pr/contention.py` accepted 16
  shared trials and rejected 16 split trials and four changed listings.
- `timeout 60s python3 -I -B marketing/pr/publication.py` reproduced the
  serialized controls and generated entry branches on the host.
- `timeout 60s python3 -I -B marketing/rv64-evaluation.py` passed 21
  independent boots. Cold at 17 after profiling cost 232 versus 233
  for the pair. Recovery at 48 lost 565 to 543 and tied warm.

Runtime should bind reviewed inputs, link order, member, map, trace and
ELF digest to one target build. If overlap is possible, record the
second caller's lock acquisition, internal state read, branch and unlock
on the published cell. Target allocator evidence for PR 28 is also open.
[OS review](os-evaluation.ja.md) compares published Product `f3299a0b`
and Runtime `c4dd0259` without importing either. Failed retry retained
three bits at 40 versus 32 modeled units. Adaptive monitor recovery
cost 3,533 more instructions than fixed. A common guest replay,
security evidence and net gain remain open. No model trial or full gate.

## Earlier PR 66 revision check

2026-12-15 · [日本語の判定書](pr/revision.ja.md) · [Offline regression](pr/revision.py)

Reviewed the preliminary comparison, local research, RV64 contract and
previous PR results. Independently checked these primary references.

- [GitHub Get a pull request](https://docs.github.com/en/rest/pulls/pulls#get-a-pull-request)
  identifies the pre-merge `merge_commit_sha` as a test merge when
  mergeable. Pin it separately from head and require the tested SHA.
  Mergeability supplies no verification result.
- [Git merge-base](https://git-scm.com/docs/git-merge-base) distinguishes
  a best common ancestor from a branch tip. Use `--is-ancestor` on
  local objects and compare that history with the branch resolved by
  [GitHub Compare two commits](https://docs.github.com/en/rest/commits/commits#compare-two-commits).
  Its commit range follows `git log BASE..HEAD`. Checking only the PR
  file list or the README blobs would miss changes on the base branch.

## PR 66 remains on hold

At head `966dd97f94748624ec2a9217675d267913f892f0` the PR metadata
reported base `af8c545fa556663c3e803fa115690daf52b3f01e`. Comparing
main to head resolved main to `0660c88cf34e251d14f93e3826314a8765c17309`
and the common ancestor to `af8c545f`. The test merge
`742fcc12ede7eff02b07184dbdf575760f27dd5e` differed by one file
from that main, 15 from the ancestor and 14 from head. The two base
snapshots share both README and SessionRV64Boundary blobs. The latter
does not distinguish them despite its change in the ancestor commit.

`timeout 30s python3 -I -B marketing/pr/revision.py` exited 0. Local
Git confirmed four commits and 14 added files. The offline fixture
matched one synthetic complete record and refused nine controls.
README-only comparison missed seven. The actual conflicting metadata
stayed on hold even after substituting main because no integration run
was supplied. Actions returned no runs for head or test merge. The
observations were separate reads. Neither the reason for the discrepancy
nor the outcome of any external gate is known. Integration should
refresh both refs and merge parents together and tie the uncached
gate log and audit totals to the exact final SHA. No PR code executed.

PRs 1, 24 and 28 retained the previously assessed revisions below.
PRs 67 and 70 through 73 were still drafts. No readiness inferred.
[OS review](os-evaluation.ja.md) distinguishes Product `b5ba4c73`
timeout fallback from Runtime `84a0aac8` operator input separation.
Both are published observations only. A shared end-to-end replay,
measured model cost and release evidence remain open.

## Repair of the PR 24 host trial

2026-12-15 · [日本語の判定書](pr/publication.ja.md) · [Independent test](pr/contention.py)

Preserved the two-thread caller as fixed test input in Python. No
standalone C file is needed. Rechecked the installed runtime contract
and compiler input handling before the repair.

- [GCC overall options](https://gcc.gnu.org/onlinedocs/gcc/Overall-Options.html)
  applies `-x c` to subsequent inputs until reset. Use `-x none` after
  stdin so the pinned shared library remains a linker input.
  [Lean 4.36.0 lean.h](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/include/lean/lean.h)
  lines 3467–3474 return the slot directly at state 1. Keep this real
  inline warm call alongside B's explicit cold entry.

- [Lean 4.36.0 object.cpp](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/runtime/object.cpp)
  lines 2701–2724 wait and compare-exchange the lock, then load state.
  Only an unpublished cell calls the initializer, stores the pointer,
  marks it persistent and publishes 1. Both paths unlock. Arrange B's
  observation inside A's initializer and count callbacks even on equal
  tagged results. These are standard runtime semantics only.
- [GDB watchpoints](https://sourceware.org/gdb/current/onlinedocs/gdb.html/Set-Watchpoints.html)
  require hardware for rwatch and awatch. A value-change watch cannot
  establish an unchanged read. Child tracing was denied before any
  watchpoint could be tested. Keep the internal load unobserved.
- [GNU objdump](https://sourceware.org/binutils/docs/binutils/objdump.html)
  limits --disassemble=symbol to the named function for a function
  symbol. Use Intel syntax on the pinned x86-64 library to check the
  successful CAS path, branch targets and publication order separately
  from the two-thread observations. No dynamic trace follows from this.

## PR 24 remains open

Public draft head `8582fab2beec6e7cccde46a5456be878c78b0bd6` against
`0660c88cf34e251d14f93e3826314a8765c17309` remains mergeable. No PR code
was run. The earlier conflict check stands. All three commands exited 0.

- `timeout 60s python3 -I -B marketing/pr/contention.py` saw state 0
  and lock 1 in both threads in 16 shared trials. B observed 1 on
  return, both results and warm reuse were 7, one callback. All 16
  separate-cell controls also returned 7 three times but were rejected
  for two callbacks. Four altered listings failed, including a missing
  reread. No runtime instructions were changed.
- `timeout 60s python3 -I -B marketing/pr/publication.py` passed the
  existing serialized controls and generated entry checks. Runtime
  should identify the linked guest implementation, establish whether
  overlap is possible and record B's acquisition, state load, branch
  and unlock on that cell. B can be delayed after its initial
  observation here. Actual waiting and the internal read remain open.
- `timeout 60s python3 -I -B marketing/rv64-evaluation.py` passed 21
  boots. Cold at 17 after profiling was 232 versus 233 for the pair.
  Recovery at 48 lost 565 to 543. [OS hold and trust limits](os-evaluation.ja.md).
  Published Runtime `1a7932be` saved 2837 instructions against best
  fixed on long phases but lost 2059 on short ones. Product `24627036`
  lost 10 modeled units with continuous activation. Neither was imported
  or executed. Compact input through offline recovery remains untested.
  No model trial, full gate, release or posting.

## Earlier evaluations retained

2026-12-15 · [PR 1](pr/entry.ja.md) at `58046ee2` on `6799cb66` was
unchanged. [108 independent boots](pr/entry.py) with QEMU 10.2.1
showed that entry presence missed all 36 forced reentries. Six icount
boots logged Trace, stop, Trace for one guest store. Nine altered
observations failed. Keep ELF and UART checks and measure READY
separately. The original duplicate and receiver coverage remain open.

2026-12-15 · [PR 28](pr/allocation.ja.md) at `6b52271c` on `0660c88c`
added 45 lines and preserved the heartbeat trace. The [host test](pr/allocation.py)
passed seven cases. Nine bytes rounded to 16. With B = 2^63, M = 2^64 − 1,
boxed reads returned (B, B+1) and (M, 0). Four wrong expectations failed.
The linked session allocator, refusal charges and limited pool need target
checks. The host small allocator charged once for each valid core size.

2026-12-15 · [PR 24](pr/publication.ja.md) at `8582fab2` on the same
base as #28 retained 485 lines and added 45. Conflict cleanup confirmed.
The [host test](pr/publication.py) saw one initializer per shared cell.
Two of four split-cell controls escaped return-only comparison. Generated
C marked end before testing success. Only success dispatched. See the new two-thread
check above for the remaining limitations.

2026-12-15 · [RV64](os-evaluation.ja.md) at `744b7d6` used
[typed Mask, VM and RV64](RV64Evaluation.lean) with signed inputs, live
scratch, low fuel and malformed or wrong offers. One of six offers matched.
The [offline replay](rv64-evaluation.py) matched 1,740 records over 42
boots with 14 recoveries. Against the pair, six profiling calls plus 16
more tied cold, 17 won by one instruction. Warm reuse saved one per call.
At 48 the fault path cost 565 versus 543 cold and tied warm. The proof
covers restricted block semantics. The caller, emulator, recovery and
timing remain empirical. The [Wasm demo](wasm-evaluation.sh) is unchanged.

2026-12-15 · [Crossing](retro-harness-evaluation.ja.md) at `aa411ae` used a fourth move to distinguish three revisions. Pairwise agreement missed 5 of 35 stale pairs, expected positions missed none. The earlier saved-route check found 13 walls breaking a route to cell 63 without changing distance. The rule replay appendix retains the 484-case sweep. No engine or human trial.

2026-12-15 · [ROM Lab](rom-lab-evaluation.ja.md) at `7e399e2` checked 196,608 synthetic byte cases and 18 refusals. Empty audio could pass equality. Browser trial pending. [Wasm](wasm-evaluation.ja.md) at `9df6d43` distinguished fuel 4 and 5 for identical valid 34-byte modules. The [demo](wasm-evaluation.sh) depends on local source order and formatting. No general Wasm guarantee.
