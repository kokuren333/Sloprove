# LP64 allocation and heartbeat probe

Run with the pinned Lean 4.36.0 Linux x86-64 mimalloc distribution and GCC.
This opt-in host test uses a private C++ symbol for a non-allocating counter
snapshot. Other runtimes and ABI versions may lack that symbol.

```sh
p=$(lean --print-prefix)
out=$(mktemp -d)
gcc -O2 -Wall -I"$p/include" experiments/heartbeat-lp64/probe.c \
  -L"$p/lib/lean" -Wl,-rpath,"$p/lib/lean" -lleanshared -o "$out/probe"
"$out/probe"
```

[Allocation lemmas](../../tests/SessionRV64Allocation.lean) describe
the core size precondition and the rounded header. A request of 9 rounds
to 16. A direct core call with 9 violates the precondition. The probe's
own guard rejects 0, 9 and 1032 before calling the core and checks that
the counter stays unchanged. This makes no assertion about runtime
behavior on out-of-contract arguments.

All 1,024 positive requests through the small allocation wrapper must
round to the next multiple of eight (including the size itself) and
charge once, even at wrap. The setter discards a high limb.
[HeartbeatReadTrace](../../tests/HeartbeatReadTrace.lean) models the
returned value before the charge. The probe checks the actual returned
Nat and the counter separately. At and above 2^63 the split-counter
prediction of no charge must disagree. At 2^64 − 1 the counter wraps to zero.

The standard gate checks the Lean files. Run this probe separately.
The host experiment gives no evidence for an RV64 board, its allocator,
or a freestanding runtime.
