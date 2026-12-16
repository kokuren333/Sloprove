# Instrumented RV64 board

Opt-in, fixed-input experiment only. No external receiver, product startup,
full Init, arbitrary precision compatibility or Proof Gate certification.
Single hart, 64 KiB monotonic arena, closed numeric domain, reset between runs.
The two idle markers omit the call. They do not measure UART polling.

From repository root on Linux x86_64 use a new output directory.
Use Lean 4.36.0 (611c117b) full distribution including sources and Clang
23.1.1 / LLD, libLLVM-21.so, GCC 15, GNU binutils, Python 3.14, Bash,
and qemu-system-riscv64 10.2.1 in PATH. No downloads.

    timeout 300 bash boards/rv64-limited/build.sh new-build

The reviewed experiment board, runtime, LLVM bridge, linkage and generated-C
instrumentation are retained. The build checks the eight repository inputs,
checks the repository admission examples and requires byte-identical ELF
before executing the host comparison and one bounded QEMU boot.
The LLVM bridge rewrites IR and is specific to these tool versions.
Review any input or compiler change before establishing another digest.
No generated C is written to the repository source tree.

    python3 -I boards/rv64-limited/boot.py new-build/board.elf new-run

Inspect result.json, stderr, entry.trace and uart together. A timeout,
nonzero exit, missing or repeated entry PC trace or any changed byte fails. The denial
markers are required successful outcomes. Six VM step calls include
accounting and execution for three charged instructions.

Run `python3 -I boards/rv64-limited/test_entry.py` to check the entry
trace verdict using synthetic records. A repeated record makes the
measurement inconclusive. It does not establish that the guest rebooted.
