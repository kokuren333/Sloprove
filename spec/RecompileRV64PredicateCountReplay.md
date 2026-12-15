# Compact AxiomLang to recoverable rolling COUNT_LT 7

2026-12-16 · Can one nine-byte predicate authorize a whole batch while a
failed retry commits only the preceding windows? Predict that a malformed
fourth frame denies all work even with a double fault scheduled for the
third. With valid frames, expect exactly two publications on double failure
and four after one successful retry. Predict a loss against fixed rolling.

## Design evidence checked 2026-12-16

- [Open Policy Agent bundle signing](https://www.openpolicyagent.org/docs/management-bundles#signing)
  checks both file-set equality and individual contents before activation.
  Failed verification preserves the active bundle. Some evaluation commands
  omit verification. Require the same preflight in all four modes, including
  on a warm slot. Reject lazy per-frame admission because it could publish
  before discovering a malformed suffix.
- [Cosign verification](https://docs.sigstore.dev/cosign/verifying/verify/)
  normally compares the claimed image digest with the actual image.
  Disabling claim checks separates signature success from that comparison.
  Refuse a cached approval bit or version alone. Bind each actual byte
  pair and offer to the locally recovered Mask. Neither reference proves
  threshold semantics, funding or truthful liveness. No signatures involved.

## Interface and proof boundary

`Recompile.RV64.Predicate.CountReplay.replay m old b batch` takes only
`b` from the proposer. Use `none` initially, then only the returned local
slot. Keep the caller's revision 1 distinct from source version 1 and
host plan transport. No imported selector, executable bytes from a model,
or changes to guest permissions. The [existing decoder](RecompileRV64Predicate.md)
checks `1:i32:x<7` through EOF, Raw, inference, erasure and independent
intent before compilation and lifting. The caller supplies 1–16 immutable
windows of eight signed i32 values and reserves 32 RV64 body words per
window including a retry. Inspect at most 17 frame cells for length.
Reject underfunding even when the actual path would be cheaper.

- `admission_iff` identifies the exact ordered trials, including both
  private fault fields. Check lengths before FAIR entry construction.
  Every last request supplies the contract for all eight fresh calls.
  Require the original little-endian pair at fuel 2, dead a1 and exact
  single at 1 even to benchmark the pair. A missing validation credit
  still permits the original or an existing validated hit.
  `refused_unchanged` returns the old slot with no execution on denial.
- `published_exact` connects the actual typed predicate, signed comparison,
  emitted blocks and `recompile_sound` via `accepted_recompile` to the
  numeric prefix of the original frames. It preserves the [slot invariant](RecompileRV64Rolling.md).
  `complete` rules out short successful runs. `terminal_prefix` preserves
  all prior publications and the selector, adds one failed audit row and
  skips all suffix execution. The [recovery rule](RecompileRV64CountRecovery.md)
  compares an independent signed recount with each private reading.
- `resource_bound` gives at most 256 calls, 512 body instructions within
  the supplied budget, and 16 selector validations. The source check
  is separate. The three-node tree takes eight inference units. Allow
  12 bytes for both blocks and 263 packed bits for one reusable slot.
  Lists, audit, drafts, retry space, checking and caller storage are extra.

Trust truthful host metadata, private intact state, reliable checking,
serialized fresh calls and atomic installation. Only private counts may
be disturbed. Bound allocation before constructing Lean values. Transport,
loader, caller traps, concurrent effects, corrupted state, post-publication
recovery, image size, peak RAM, latency, energy and area remain outside
the proof. No estimate of OS isolation or end-to-end guest performance.

## Results

At starts 0, 2, 4 and 6 in
`[-8,6,7,8,-1,0,9,10,6,7,-2147483648,2147483647,6,-1]`,
the typed expression and encoded VM (stack 3, fuel 6) agreed with
signed arithmetic. All four modes returned [4,3,4,4] clean, after
substituting 5 for the third 4, and after vetoing that window.
Substituting 0 on retry left [4,3] and the start-2 slot. Admission denied
digit 8, trailing NUL, stale revision, 127 instead of 128 words, empty
and 17-frame batches, malformed original, live scratch, low fuel, absent,
overlong, mispriced or wrong-threshold offer. Sixteen frames passed at
512. After NUL rejection, the next valid window reused both entering calls.

Each cell gives body instructions / illustrative total units. Use the
[recovery rates](RecompileRV64CountRecovery.md) with 5 per reached dispatch,
plus 12 per source check and 3 per submitted frame for preflight even
on terminal refusal. These prices are assumptions. No denial timing.

| Third window | Pair | Fixed compact | Fixed rolling | Adaptive |
| --- | ---: | ---: | ---: | ---: |
| Clean | 64 / 884 | 32 / 634 | 14 / 422 | 15 / 430 |
| Retry or veto | 80 / 1078 | 48 / 834 | 30 / 622 | 32 / 638 |
| Failed retry | 64 / 863 | 40 / 677 | 28 / 539 | 29 / 547 |

`break_even` cancels common preflight and publication work for the same
initial slot, batch and faults. Adaptive must recover any extra setup
from scan savings over both fixed modes. It loses 8 or 16 units to
fixed rolling. Repeating these cold runs cannot pay back any positive
extra cost. Best of four tested, no optimum or model trial claimed.

**Handoff.** Product should distinguish admission denial from a stopped
run with a usable prefix. Runtime should replay the same four rows in a
bounded guest caller and check private readings, actual commits, slot,
retired instructions, image and peak RAM. Report the fixed rolling win.
QEMU below checks only individual block results, including discarded work.

## Reproduction

Lean 4.36.0 targeted checks passed. QEMU 10.2.1 matched 20 register
pairs on the adaptive failed retry. Reuse the local [register dumper](RecompileRV64.md)
with no NIC or firmware. Check the exact inputs and both encodings before
loading any words. Admission, fault substitution and publication run in Lean.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64PredicateCountReplay
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64PredicateCountReplay.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64PredicateCountReplay.lean
lake env lean -DwarningAsError=true tests/RecompileRV64PredicateCountReplay.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateCountReplay.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileRV64PredicateCountReplay.lean blocks | python3 -c "$(sed -n '/^mask = /,/^cases = /p' spec/RecompileRV64.md | sed '$d'; sed -n '/^```python$/,/^```$/p' spec/RecompileRV64PredicateCountReplay.md | sed '1d;$d')"
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
~~~

```python
import json, struct, subprocess, sys

if not __debug__:
    raise RuntimeError("enable assertions")
rows = [json.loads(line) for line in sys.stdin]
samples = [-8,6,7,8,-1,0,9,10,6,7,-(1<<31),(1<<31)-1]
assert len(rows) == 20
pair = struct.pack('<II', 0x00700593, 0x00b52533)
single = struct.pack('<I', 0x00752513)
cases = []
for i, (x, block, fuel, a, t, k) in enumerate(rows):
    assert x == (samples + samples[4:])[i]
    slow = i == 0 or i >= 12
    assert bytes(block) == (pair if slow else single)
    assert (fuel, a, t, k) == (2 if slow else 1, int(x <= 6), 7 if slow else 100, 0)
    cases.append((x, block, a, t))
replay(cases)
print(len(cases), 'register pairs matched')
```
