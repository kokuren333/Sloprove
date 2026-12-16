# LLVM Shootout fib2 in Node

From the repository root on Linux with Node 26.13.1 and
`SLOPROVE_WASM_FIXTURES` set to the supplied read-only directory, run

```sh
node marketing/bench/fib2.mjs
node --test --test-isolation=none marketing/bench/fib2.test.mjs
```

The [runner](fib2.mjs) takes no user arguments or input modules. It
writes one JSON report to stdout. The [recorded run](fib2-results.json)
adds the measurement date. Failure exits 1 without partial timings.
The [tests](fib2.test.mjs) skip just the live run if the variable is unset.
An explicitly configured but incomplete directory fails.

## What the numbers mean

The target is the exported wasm32 `fib` function. Linker garbage
collection removes the program entry point. The C function returns 1
for both 0 and 1. An iterative JavaScript oracle checks all 15 calls
per process. The fixed vector [0,1,2,10,20,30] gives
[1,1,2,89,10946,1346269]. No native lit run, default input 43, I/O,
official score, optimizer execution or proof of equivalence.

Each of seven rounds starts three fresh Node processes sequentially.
Build order rotates from O2, Oz, Binaryen to Oz, Binaryen, O2 and then
Binaryen, O2, Oz. Each child verifies pins again before any Wasm API.
One child has a 5 second timeout and a 4096 byte output cap per stream.
The six fixed input files must be regular files of at most 16 KiB each.
The bounded reader preserves binary bytes through Latin-1. Require the
revision plus LF, and one exact lowercase SHA-256 entry with two spaces
per pinned source or module in `SHA256SUMS`. Neither a local manifest
edit nor a new file can add a variant.

Each `samples_ns` row represents one process in round order.
`process.hrtime.bigint()` measures elapsed intervals in nanoseconds.

1. Time `WebAssembly.validate`, then synchronous `new WebAssembly.Module`
   and `new WebAssembly.Instance` separately. The compile field is the
   constructor interval after validation. Lazy compilation can occur later.
2. Time the first `fib(30)`, check the result, then perform five checked
   warmup calls and time three more individual calls on the same instance.
   Finish with the six untimed checks. Every call must match.
3. Compute each cold median over seven observations and the warm median
   over all 21 calls. Warm observations from a process share runtime
   state. No trimming, CPU isolation, fixed V8 tier or timing threshold.

The clock includes the JavaScript call boundary and timer overhead.
Startup, fixture reads, hashing and result checks are outside the timed
intervals. Cold means first use in a new process with OS caches uncontrolled.
No launch-to-result cost or speed guarantee follows from these samples.

## Size and proof boundary

The harness validates all three modules and compares the SHA-256 of the
bytes before and after the framed code section concatenated together.
It admits only the pinned section order 1, 3, 5, 7, 10, 0 with single-byte
payload lengths. Section sizes include the ID and length. All three share
43 leading bytes and 75 trailing custom-section bytes. Keep both in the
total. No data section or data count exists here.

Each build carries a `sloprove-wasm-v1` **identity control**. The harness
copies and revalidates the same bytes in memory. `elide-zero-active-v1`
has no segment to remove. `fresh_zero=false`, `optimizer_run=false` and
`reason=no_data` apply to this local check. There is no separate Sloprove
fib2 output to time. No binaries are written.

Published research `a86b4196aee71486a633df3231eefb68f76b4834` proves
`check_sound` for an ordered active-write model including the memory
visible on a trap. The check requires evidence of freshness, no passive
reads or index uses, bounds, disjoint prior writes and a zero payload
over initially zero bytes. `propose_sound` relates the fixed Watris
2987 and 2708 byte frames and their common successful initialization.
The caller must establish the surrounding section layout and host facts.
The ordinary pilot CLI validates both modules and reports scope. Its
separate checked wrapper requires the pinned Watris input and a freshness
assertion, then compares the candidate with Lean's proposal using a
zero-memory model. This cannot inspect actual host freshness. Neither
CLI glue nor full module behavior, fib2, performance or deployment is
covered. The pilot was inspected read-only. No sibling code ran.

## Build provenance

The [pinned LLVM source](https://github.com/llvm/llvm-test-suite/blob/991f4160d4d6019d00064127d0a50ef905cc057e/SingleSource/Benchmarks/Shootout/fib2.c)
is at revision `991f4160d4d6019d00064127d0a50ef905cc057e`. The recorded
JSON includes the source and all three module SHA-256 digests. The
fixture recipe below uses `SYSROOT` for the Emscripten cache sysroot
and `clang` for the selected driver. These are provenance commands for
a separate authorized build directory containing that source. The
benchmark does not run them.

```sh
clang --target=wasm32 -ffreestanding -nostdlib --sysroot="${SYSROOT:?}" -O2 fib2.c -Wl,--no-entry,--export=fib,--strip-all -o fib2-O2.wasm
clang --target=wasm32 -ffreestanding -nostdlib --sysroot="${SYSROOT:?}" -Oz fib2.c -Wl,--no-entry,--export=fib,--strip-all -o fib2-Oz.wasm
wasm-opt -Oz fib2-O2.wasm -o fib2-binaryen.wasm
```

The supplied notes list Clang 20 and Binaryen 119. Local version probes
`clang-20 --version`, `wasm-ld --version`, `wasm-opt --version` returned
20.0.0git, LLD 20.0.0 and 119 (version_119-69-g34906bfbc). The default
`clang --version` returned 23.1.1. The original fib2 driver, linker and
sysroot builds lack independent attestation. Require the recorded
digests even if tool names match.
