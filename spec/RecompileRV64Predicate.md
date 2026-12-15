# Compact AxiomLang predicate admission and offline RV64 replay

2026-12-15 · Can nine untrusted bytes select exactly the intended typed
comparison and survive an incorrect replacement and a veto? Prediction:
all ten digits type-check, only 7 reaches execution, and both four-sample
traces count two alerts. A check of the result at 6 alone would accept 8.

## Design evidence checked 2026-12-15

- [CEL-Go environment options and Ast.OutputType](https://pkg.go.dev/github.com/google/cel-go/cel)
  distinguish parser input in code points, recursion, node count including
  expansion and checked output type. The docs describe AST ingestion
  outside parser recursion checks. The [July 2026 implementation change](https://chromium.googlesource.com/external/github.com/google/cel-go/+/be9dacd3025c8615df95acf4e18a91cb96dd6c86)
  adds bounded depth validation before checking or planning. Keep a byte
  cap and a fixed three-node tree before inference. Accept no serialized
  AST or general expression syntax.
- Postcard 1.2.0 [take_from_bytes](https://docs.rs/postcard/1.2.0/postcard/fn.take_from_bytes.html)
  exposes the remaining slice. Its [from_bytes](https://docs.rs/postcard/1.2.0/postcard/fn.from_bytes.html)
  omits it. A successful prefix parse leaves framing ambiguous. Require
  exact canonical bytes through the end, including rejection of a NUL
  suffix. Full consumption alone cannot distinguish the wrong threshold.

## Contract for product and runtime

`Recompile.RV64.Predicate.replay s bytes requests` takes a caller-owned
[adaptive selector](RecompileRV64Adaptive.md), initially cold. The only
proposal is the byte list. Version 1 spells `1:i32:x<d` in ASCII for one
decimal digit d. The existing RV64 interface sign-extends a signed i32,
so `i64` would promise unsupported inputs. Host v1 plans remain separate.

`decode_iff` covers every byte list. Inspect index 8 and compare at most
the first ten bytes to the nine-byte encoding. `infer_erase_exact` fixes
integer slot zero and Boolean output. Each tree has two levels and costs
eight `inferCounted` units, excluding decoding, outer type check, erasure,
compilation and execution. `checkIntent_iff` independently pins the raw comparison
to 7. `accepted_intent` identifies the typed mask, its compilation and VM
result with three slots and six fuel. `build_iff` lifts the compiled bits.
`accepted_recompile` applies `recompile_sound` to the little-endian pair
`93 05 70 00 33 25 b5 00` and single `13 25 75 00`.

Recheck the proposal and up to eight calls before execution. Inspect at
most nine list cells for the batch length. Require nonempty input, exact
pair with fuel two, dead a1 and exact single offer with fuel one throughout.
The caller supplies fresh inputs, arbitrary scratch, check credit and veto.
On refusal return the original selector and no reports. On success keep
only the last selector across batches. Without validation credit a warm
call stays on the pair. A late veto clears the selector before running
the pair once. `replay_sound` proves ordered a0 values, zero spare fuel
and exact count even across vetoes. Scratch is hidden in that theorem.

The pure fragment has no effect constructors or permission fields.
The proof starts with Lean lists and inherits the [RV64 assumptions](RecompileRV64.md).
Bound transport and allocation before constructing lists. External parsing,
intent selection, actual liveness, loader, alignment, interrupts, emulator,
host isolation, persistence and post-effect recovery are outside the proof.
No production gate, guest admission code or OS security guarantee follows.

## Results and cost

The targeted commands below passed. All ten digits behaved as predicted.
Three selector states each refused 17 bad sources, eight bad final requests
and empty or nine-call batches. Eight calls passed. The fixture also covers
i32 extrema and missing credit. On inputs `[-8,6,7,8]` the VM and selected
blocks returned `[1,1,0,0]` twice. Between trials a well-typed 8 was refused
without losing the hot selector. The next call vetoed reuse and the batch
finished hot. QEMU 10.2.1 matched 24 raw register pairs across the pair,
single and selected blocks. Only the blocks ran in QEMU.

| Four calls | Body words | Illustrative adaptive units before extra admission |
|---|---:|---:|
| Cold adaptive | 5 | 74 |
| Hot with first reuse vetoed | 6 | 89 |
| Fixed pair | 8 | 80 |
| Fixed single where permitted | 4 | 40 body only |

Use setup 4 per trial, word 10, dispatch 2, validation 8, reuse 2 and
recovery 5. `break_even` also charges incremental admission in these same
units. Cold ties the pair at six extra units. Recovery already loses.
The eight checker units use a separate metric. `static_floor` rules out
beating the single's body charge on clean calls at equal word prices.
The scoped minimum is four bytes per block. Keeping both bodies needs
twelve bytes. No total image, peak RAM, latency, energy, area or net
speed measurement. No model run, token count or monetary cost estimate.

Hand off the exact input and rejection cases for independent guest replay.
Compare the guest's actual bytes and observations to this fixture before
extending syntax. Measure all development prompts, retries and repairs on
held-out requests only when authorized model resources are available.

## Independent replay

Use Lean 4.36.0 and Python with assertions enabled. Reuse only the local
[register dump routine](RecompileRV64.md). It boots QEMU virt with no NIC
or firmware. Check every row against independently fixed encodings before
loading the owned blocks. The model has no channel for instruction bytes.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Predicate
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Predicate.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Predicate.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Predicate.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Predicate.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileRV64Predicate.lean | python3 -c "$(sed -n '/^mask = /,/^cases = /p' spec/RecompileRV64.md | sed '$d'; sed -n '/^```python$/,/^```$/p' spec/RecompileRV64Predicate.md | sed '1d;$d')"
~~~

```python
import json, struct, subprocess, sys

if not __debug__:
    raise RuntimeError("enable assertions")
rows = [json.loads(line) for line in sys.stdin]
pair = struct.pack('<II', 0x00700593, 0x00b52533)
single = struct.pack('<I', 0x00752513)
assert len(rows) == 8
cases = []
for i, (x, block, fuel, a, t, k, heat, veto) in enumerate(rows):
    assert x == [-8, 6, 7, 8][i % 4]
    assert heat == [1, 2, 2, 2, 0, 1, 2, 2][i] and veto == (i == 4)
    fast = heat == 2
    assert bytes(block) == (single if fast else pair)
    assert (fuel, a, t, k) == (1 if fast else 2, (x - 7) >> 32 & 1, 100 if fast else 7, 0)
    cases.extend([(x, pair, a, 7), (x, single, a, 100), (x, block, a, t)])
replay(cases)
print(len(cases), 'register pairs matched')
```
