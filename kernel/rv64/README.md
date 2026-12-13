# RV64 virt receiver

From a clean tree, use Lean 4.36.0, Clang/LLD 23.1.1, libLLVM-21.so,
Python 3, GNU make and binutils. Run VERIFY_NO_CACHE=1 scripts/verify.sh
before interpreting any result. The make targets do not certify an image.

    make -f kernel/rv64/Makefile rv64 RUNTIME=/absolute/path/runtime.a
    make -f kernel/rv64/Makefile rv64-limited

Each target creates .lake/<target> once. Use a fresh build tree for repeats.
The production link needs a freestanding RV64IMAC LP64 medany archive
with Lean ABI and transitive Init dependencies. The target supplies Init,
Init.Prelude, Init.Data.List.Basic, Init.Data.Int.Basic and Init.GetElem.
Do not replace initialize_Init. The optional archive follows these objects.
An absent archive deliberately exposes missing symbols in link.err.
Never load a failed link. The limited target is an experimental alternative
using the experiment's restricted runtime, Prelude initialization and 64 KiB
monotonic arena. Do not mix it with standard MPZ objects. rv.py and
virt.ld derive from the upstream board experiment. The IR conversion needs separate validation.

For a linked image use QEMU virt, TCG, 128 MiB, one hart, -bios none,
-kernel image.elf, -nic none, no monitor, serial stdio under a timeout.
The first line is RV64 or LIMITED. Wait for READY. Send one ASCII byte
at a time and read one LF-terminated response before sending the next.
A..Z encode integer 0..25, a..z add two to that integer, ? is Bool true,
! checks rejection of a locally constructed capacity mismatch, . ends.
Other bytes are invalid. Results are used:vv (decimal), DENY,
DENY RESTORE or INVALID. Eight frames close the receiver even on denial.
Each accepted request starts fresh with fixed cap 20, quantum 3, one tick,
budget 3. No raw state, policy or native code is supplied by the sender.
No timeout inside the guest. Interrupts remain disabled. Fatal errors
cannot resume the receiver. No general snapshot decoding or persistence.
