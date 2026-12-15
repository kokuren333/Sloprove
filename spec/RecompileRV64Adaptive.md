# 2026-12-15 · Adaptive RV64 selection at fresh calls

Can a hot site avoid repeated RV64 validation across changing arguments
without reusing a result or changing an observable register? Predict one
check on four consecutive eligible calls, no stale commit after a liveness
change and no strict gain if dispatch costs a whole saved word.

## Evidence checked 2026-12-15

- [PEP 659, Specialization (2021)](https://peps.python.org/pep-0659/#specialization)
  uses saturating counters and the generic operation on a miss. Adopt
  bounded hotness. Clear immediately on a key mismatch to avoid carrying
  an invalid decision across calls. Do not rewrite running code.
- [CoreJIT, POPL 2021, pp. 4–5](https://janvitek.org/pubs/popl21.pdf#page=5)
  separates an untrusted profiler from verified optimization and records
  points where a base state can be reconstructed. Restrict switching to
  fresh inputs before either block runs. A veto after externally visible
  effects would need a different proof.
- [CPython issue 149212, May 2026](https://github.com/python/cpython/issues/149212)
  reports a slower JIT workload with repeated validity checks and many
  dispatches. Include an adverse cost case. Its measured rates cannot
  price RV64 words. The [ISA 20240411](https://docs.riscv.org/reference/isa/v20240411/unpriv/rv32.html)
  specifies a signed comparison with a sign-extended immediate for SLTI.
  Only the pair writes a1. The caller must supply its liveness.

## Contract and handoff

Start at `Recompile.RV64.Adaptive.State.cold`. For each fresh request
call `Recompile.RV64.Adaptive.step` and retain only `Report.next`.
`fixture` is the deterministic proposal source. `Report.block` exports
the selected bytes and fuel for independent replay. `block_eq` checks
even the raw scratch value. Replay is offline, never a second publication.

The fixed typed Mask is x < 7. Exact little-endian pair
`93 05 70 00 33 25 b5 00` at fuel 2 or refusal, including excess fuel.
A malformed original cannot be run as fallback. The only eligible offer
is `13 25 75 00` at fuel 1 with dead scratch. Compare against constants
of eight and four bytes including the end of each list. Only offer data
is untrusted. The caller supplies the immutable source, sign-extended
i32 input via BitVec 32, arbitrary a1, live flag, fuel, check credit and
late veto. Bound incoming buffers separately before allocating them.

Cold runs the pair. Warm needs one validation credit to call the real
`RV64.recompile`, otherwise it stays warm on the pair. Hot holds a
Lean certificate for this single key, following the [Reuse](RecompileReuse.md)
pattern. A hit rechecks eligibility with the current bytes and budgets
and needs no new credit. No external cache import. A veto invalidates
the slot, retains the check or reuse charge and rolls back a staged
decision before running the reference once. Unlike the [hosted
journal](RecompileHosted.md), there is no speculative execution here.

`step_sound` applies `recompile_sound` to this request. `trace_sound`
covers arbitrary finite streams, including failure, result count, a0,
live a1 and zero remaining fuel on success. The VM oracle uses six fuel
and three slots. Assume the [RV64 subset](RecompileRV64.md), aligned
fresh entry, executable immutable bytes and unobserved intermediate
state, timing and PC. The Lean kernel checks the pure model. Liveness,
veto generation, host transport, QEMU and loading are outside the proof.
No guest selector, scheduler, host authority, trap distinctions, in-flight
switch, post-effect recovery or persistence across boots.

## Cost and result

One decision slot with three logical states, counter 0–2, at most one
check and one block per call. Both fixed bodies require 12 bytes together
versus eight for the pair alone. The existing four-byte minimum applies
only to the dead-scratch block. Total image, RAM, cache representation,
latency, energy and area are unknown. Offline trace storage grows with
the number of requests.

`break_even` charges setup once (include discovery and migration), extra
dispatch including screening and profiling on every call even on refusal,
validation, reuse and recovery by event. Use a single unit and equal word
prices. Common costs cancel. Each commit saves one word. With illustrative
prices (setup, word, dispatch, validation, reuse, recovery) = (4,10,2,8,2,5),
three clean calls tie at 60, four cost 74 versus 80 after two hits.
Vetoing the fourth costs 89. The mixed 13-call stream loses **274 to 260**
despite using 20 body words instead of 26. These are exact model calculations.
No empirical break-even estimate or model evaluation. `no_gain` proves
that a dispatch premium of one word or more rules out strict gain for
every trace.

The targeted commands passed. Inputs −1, 6, 7, 8 gave 1, 1, 0, 0 with
one validation and two hits. The mixed stream includes both i32 extremes,
live scratch and vetoes on verification and reuse. QEMU 10.2.1 returned
all 26 expected register pairs. Additional Lean controls exercised three
states against seven bad offers or liveness changes and five invalid
sources or budgets, plus missing credit and changed scratch. At x = 6
threshold 8 also returns one and was still rejected. Next measure a
bounded batch at one fresh boundary in the runtime, including the full
dispatch premium and rollback. Keep the reference until net gain is measured.

## Bounded replay

Use Lean 4.36.0 and Python with assertions enabled. Reuse the local
[register dump harness](RecompileRV64.md) with no firmware or NIC.
The independent script checks the complete stream against fixed words
and an arithmetic oracle before loading any instruction.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Adaptive
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Adaptive.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Adaptive.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Adaptive.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Adaptive.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileRV64Adaptive.lean | python3 -c "$(sed -n '/^mask = /,/^cases = /p' spec/RecompileRV64.md | sed '$d'; sed -n '/^```python$/,/^```$/p' spec/RecompileRV64Adaptive.md | sed '1d;$d')"
~~~

```python
import json, struct, subprocess, sys

pair = struct.pack('<II', 0x00700593, 0x00b52533)
single = struct.pack('<I', 0x00752513)
xs = [-1, 6, 7, 8, -(1 << 31), (1 << 31)-1] + [7]*7
counts = [1,2,2,2,2,2,0,1,0,1,2,0,1]
rows = [json.loads(line) for line in sys.stdin]
if not __debug__:
    raise RuntimeError("enable assertions")
assert len(rows) == len(xs)
cases = []
for i, (x, block, fuel, a, t, k, count, rollback) in enumerate(rows):
    assert (x, count, rollback) == (xs[i], counts[i], i in (8,11))
    fast = count == 2
    assert bytes(block) == (single if fast else pair)
    assert (a, t, k, fuel) == ((x-7) >> 32 & 1, 100 if fast else 7, 0, 1 if fast else 2)
    cases.extend([(x, pair, a, 7), (x, block, a, t)])
replay(cases)
print(len(cases), 'register pairs matched;', sum(r[2] for r in rows), 'selected words')
```
