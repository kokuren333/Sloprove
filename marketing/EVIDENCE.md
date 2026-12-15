# Distinguish RV64 initialization providers in Sloprove PR 24 link evidence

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
