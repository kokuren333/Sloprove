# Sloprove Bench

For the pinned Watris comparison, run
`node marketing/bench/watris.mjs --fresh-zero`. See [setup and proof
limits](WATRIS.md) and [the measured size and replay results](watris-results.json).

For direct wasm32 kernel measurements with the supplied local pins, run
`node marketing/bench/fib2.mjs`. See [fib2 in Node](FIB2.md) for setup,
proof scope and limits, and [the recorded samples](fib2-results.json).

## Offline import

For the LLVM test-suite, run `node marketing/bench/llvm.mjs --fixture`.
See [Shootout-fib2](LLVM.md) for the six-file capture and limits.
Both readers require independent review before any comparison.

Run the public CoreMark 1.0 example from the repository root with Node.js
22.8 or newer on Linux. No packages, network or benchmark executable needed.

```sh
node marketing/bench/coremark.mjs --fixture
```

The [sample](fixture.json) is synthetic. Expect one `sloprove-bench-v1`
object with workload `coremark-1.0`, status `fixture`, `correct: true`
and empty metrics. Without arguments the importer reports `skipped`.

```sh
node marketing/bench/max8.mjs
node --test --test-isolation=none marketing/bench/*.test.mjs
```

The second fixture checks the public signed Max8 reference at starts
`[0,1,3,11,12]`. Its maxima are `[8,8,5,9,8]`. It scans exactly eight
values per request. The module accepts up to 65,536 signed i32 values
and 1–8,192 starts with an equal number of expected answers. A bad
range or disagreement withholds the entire output array. This smoke
test is separate from native workloads, comparative traces and holdouts.

## Collecting an operator capture

Only an authorized operator with a previously reviewed local EEMBC
CoreMark 1.0 tree and toolchain should perform these steps. They run
third-party code. The importer never builds or runs it. Keep all capture
files outside version control. Use a clean disposable build directory
containing the reviewed sources. Pin the full upstream commit and retain
the build log, port configuration, target CPU and OS, toolchain and clock
conditions for independent review. Use GNU Make, GCC, glibc, GNU Binutils
2.x and GNU coreutils on Linux. Clear build overrides and profiling
variables. Stop at any error, diagnostic or change of executable hash.

The following opt-in commands describe the supported baseline. Run them
in the reviewed CoreMark source root only. They were not run in this pilot.

```sh
set -eu
export LC_ALL=C
make PORT_DIR=posix check
make PORT_DIR=posix CC=gcc PORT_CFLAGS=-O2 compile
gcc -dumpmachine
size --version
wc -c < coremark.exe
sha256sum coremark.exe
./coremark.exe 0 0 0x66 0 7 1 2000 > run1.log
sha256sum coremark.exe run1.log
./coremark.exe 0x3415 0x3415 0x66 0 7 1 2000 > run2.log
sha256sum coremark.exe run2.log
size -A -d coremark.exe > size.log
sha256sum coremark.exe size.log
```

Keep each complete stdout file unchanged. Use just the nested
`manifest` object in [fixture.json](fixture.json) as the field layout for
`manifest.json`. Populate it from the actual records. Never relabel a fixture.

| Field | Required evidence |
| --- | --- |
| `kind`, `version`, `sourceRevision` | `capture`, `CoreMark 1.0`, reviewed 40-character lowercase hex commit |
| `target`, `compiler` | Linux GNU target triple from the compiler and exact logged version, e.g. `GCC13.2.0` or `clang version 18.1.3` |
| `flags`, `sizeVersion` | Logged flags with spaces collapsed, e.g. `-O2 -lrt`, and numeric GNU size version |
| `binaryBytes`, `binarySha256` | Positive file length from `wc -c` and lowercase SHA-256 of the reviewed executable |
| `performance`, `validation` | Numeric `argv` excluding the executable, `exitCode`, corresponding `binarySha256` and raw log `stdoutSha256` |
| `size` | Same three evidence fields as a run, omitting `argv` for the fixed size command |

Supply the directory containing those four text files as the only argument
to `node marketing/bench/coremark.mjs`. Each file must be regular, at most
16 KiB, printable ASCII with tabs and LF or CRLF. Use plain JSON strings
without escapes, decimal integers and exactly the listed keys. No shell
commands, paths or raw binaries are read from the manifest.

## Interpretation and limits

- Both logs must use the default floating-point POSIX port with argument
  seeds, automatic iterations, one context, all three algorithms and heap
  allocation. A 2,000-byte input yields 666 bytes per algorithm. The
  default memory message occupies two lines. Only performance ends with
  the CoreMark 1.0 summary. The parser checks the seed and three algorithm
  CRCs for each role. The iteration-dependent final CRC gets a format
  check only. It checks six-decimal rates, at least ten seconds per run
  and 1,000 ticks per second on the default real-time clock.
- Supported logged flags are one of `-O0`, `-O2`, `-O3`, `-Os` followed by
  `-lrt`. The logged string can omit other build options. Verify the
  full compile and link commands separately. PGO, LTO, all Sloprove
  transforms, alternate clocks, custom port output and parallel runs are
  unsupported. Upstream PGO requires its own 8,8,8 training run with
  1,200 bytes. Neither validation nor held-out inputs may train a candidate.
- A complete consistent capture returns `measured` with timed-region
  wall seconds and iterations for each run, decimal ELF `.text` bytes
  and reported file bytes. The section sum must reconcile with GNU
  size's System V total. It can include uninitialized storage and differ
  from file length. No peak RAM, whole-program code size, cost of
  training or validation outside the timed region, or net gain is inferred.
- Missing files yield `skipped` and exit 0. Invalid evidence yields
  `failed` and exit 1. Both have unknown correctness and empty metrics.
  A successful import means the logs passed these checks. The importer
  hashes stdout and compares declared executable digests. It cannot
  authenticate the executable, source, clock, environment or flags.
  Every report has `comparable: false`. Require independent supervision
  before comparison. No official score, held-out score or Lean proof
  follows from this reader.

See [run and reporting rules](https://github.com/eembc/coremark/blob/main/README.md#run-rules),
[output and CRCs](https://github.com/eembc/coremark/blob/main/core_main.c),
[POSIX timer](https://github.com/eembc/coremark/blob/main/posix/core_portme.c)
and [GNU size](https://sourceware.org/binutils/docs/binutils/size.html).
