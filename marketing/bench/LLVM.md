# LLVM test suite offline import for Shootout fib2

From the repository root with Node.js 22.8+ on Linux, replay the
[synthetic sample](llvm-fixture.json) without building or running LLVM.

```sh
node marketing/bench/llvm.mjs --fixture
```

Expect one `sloprove-bench-v1` object for `llvm-test-suite-Shootout-fib2`
with `variant=reference`, `status=fixture`, `correct=true`, empty metrics
and `comparable=false`. Run the [tests](llvm.test.mjs) with
`node --test --test-isolation=none marketing/bench/llvm.test.mjs`.

### Input and reporting limits

Pass a capture directory as the sole argument to
`node marketing/bench/llvm.mjs`. With no argument or missing evidence
the reader returns `skipped` and exit 0. Rejected evidence returns
`failed` and exit 1. Both withhold metrics and leave correctness null.
Each of six fixed files must be regular, at most 16 KiB, printable ASCII
with tabs and line endings. Use LF for the two answer files. Keep paths
and raw logs private. Only file digests and selected fields leave the reader.

A consistent capture returns `measured` and `correct=true` for this one
output check. Every report remains ineligible for ranking. Independent
supervision must confirm the source, build, input, executable, host,
timers, flags, actual validation and provenance. Matching declared
hashes cannot authenticate an operator or detect coordinated fabrications.

- Require exactly one native Linux GNU ELF test, one default RUN without
  arguments and the matching `fpcmp-target` comparison in lit's output.
  [fib2.c](https://raw.githubusercontent.com/llvm/llvm-test-suite/main/SingleSource/Benchmarks/Shootout/fib2.c)
  uses 43 by default. An iterative calculation starting at 1, 1 gives
  701408733. Require that line followed by `exit 0` in both the actual
  output and reviewed reference. The upstream reference bytes were
  unavailable for this pilot. Never reconstruct a missing reference.
- Compare lit `exec_time` to the [timeit](https://raw.githubusercontent.com/llvm/llvm-test-suite/main/litsupport/modules/timeit.py)
  summary's user CPU seconds. Keep real, user and system seconds separate.
  Require four decimal places, positive real and user times, nonnegative
  system time and at most 7,200 seconds each. Reject CPU totals over
  real time plus 0.00015 seconds for rounding. This conservative check
  can reject noisy runs. Optional instruction and cycle counters must
  agree with lit when present. They are omitted from metrics.
- Compare lit `size` to executable length and `size..text` to decimal
  ELF `.text` from [GNU size](https://sourceware.org/binutils/docs/binutils/size.html).
  Check the section sum separately. The timer excludes the later output
  check. No suite score, full cost, peak RAM, held-out evaluation or
  Lean guarantee. PGO, LTO, alternate inputs, wrappers, multiple RUN
  lines and Sloprove transformations are unsupported.

### Opt in collection by an authorized operator

These commands execute third-party programs. Use only an independently
reviewed, already installed toolchain and clean pinned local
[LLVM test-suite](https://llvm.org/docs/TestSuiteGuide.html) tree. The
offline pilot did not run them. Start outside the repository in a clean
disposable directory with no build or capture directory. Set `SUITE`
to the reviewed source root. Use paths limited to letters, digits,
underscores, dots, slashes, plus and minus signs. Use CMake 3.20 or later
compatible with that tree, Ninja, Python 3, llvm-lit, Clang and Clang++,
llvm-size, GNU Binutils 2.x and coreutils on Linux. Clear environment
overrides, profiling and lit filters. Keep all tools and data local.
Stop on errors, changed hashes, missing reference or unfamiliar commands.
Inspect the generated test and verbose build before running lit.

```sh
set -eu
export LC_ALL=C
clang --version
clang -dumpmachine
llvm-lit --version
llvm-size --version
size --version
cmake -G Ninja -S "${SUITE:?}" -B build \
  -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ \
  -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS_RELEASE="-O2 -DNDEBUG" \
  -DTEST_SUITE_SUBDIRS=SingleSource -DTEST_SUITE_RUN_BENCHMARKS=ON \
  -DTEST_SUITE_COLLECT_CODE_SIZE=ON -DTEST_SUITE_COLLECT_COMPILE_TIME=OFF \
  -DTEST_SUITE_USE_PERF=OFF
cmake --build build --target Shootout-fib2 --verbose
cd build
d=SingleSource/Benchmarks/Shootout
cat "$d/Shootout-fib2.test"
```

Continue in the same shell after confirming one default RUN and one
VERIFY against the source tree's `fib2.reference_output`.

```sh
mkdir capture
wc -c < "$d/Shootout-fib2"
sha256sum "$d/Shootout-fib2"
llvm-lit -v -j 1 -o capture/results.json "$d/Shootout-fib2.test"
sha256sum "$d/Shootout-fib2"
(cd "$d" && size -A -d Shootout-fib2) > capture/size.log
sha256sum "$d/Shootout-fib2"
cp "$d/Output/Shootout-fib2.test.time" capture/run.time
cp "$d/Output/Shootout-fib2.test.out" capture/run.out
cp -L "$d/fib2.reference_output" capture/fib2.reference_output
cd capture
sha256sum results.json run.time run.out fib2.reference_output size.log
```

Use only the nested `manifest` in the sample as the layout for a separate
`manifest.json`. Fill all fields from actual records. Never relabel the
sample. Retain the verbose commands, exact tool builds, CPU, OS, clock
conditions and original logs separately for review.

| Fields | Required record |
| --- | --- |
| `kind`, `sourceRevision` | `capture` and the suite's full lowercase 40-hex commit |
| `target`, `compiler` | GNU/Linux triple and compiler version, e.g. `clang version 19.1.0` or `GCC13.2.0` |
| `flags`, `linkFlags` | Ordered compile and link options as shown in the sample, excluding paths and driver bookkeeping. The same optimization must appear in both. Supported choices are `-O0`, `-O2`, `-O3`, `-Os`. Check all other options against the reviewed build. |
| `litVersion`, `llvmSizeVersion`, `sizeVersion` | Dotted numeric versions. Match lit's three-part JSON `__version__`, record three parts for llvm-size and GNU size 2.x separately. |
| `binaryBytes`, `binarySha256`, `afterLitSha256`, `afterSizeSha256` | File length and the three successive executable digests in order |
| `litExit`, `sizeExit`, `sha256` | Both process exit codes must be zero. Supply the final five lowercase SHA-256 values by filename without editing the files. |
