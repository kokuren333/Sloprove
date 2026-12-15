# 2026-12-15 · Deciding RV64I mask replacement from caller bytes

**Question.** When both registers are observable at exit, can we replace
the [pair](RecompileRV64.md) with SLTI without trusting a scratch flag?
Prediction: four executions decide equivalence for the supported suffixes.
They should recover one more shortening per six callers than refusing
every read before overwrite.

## Evidence checked on 2026-12-15

- [RISC-V unprivileged ISA 20260120, §1.1.4](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
  specifies signed comparison and the 0/1 results of SLT and SLTI.
  ADDI from x0 overwrites the scratch with its signed immediate.
  These facts permit a finite proof for this RV64I subset.
- [CompCert RTL Liveness, transfer and analyze_solution](https://compcert.org/doc/html/compcert.backend.Liveness.html)
  propagates required operands backward from live results. Use its
  use/definition principle for a conservative baseline. A read feeding
  another operation may be irrelevant because of that operation's values.
  No control flow here requires a fixed point.
- [Secure Optimizations on Ethereum Bytecode Jump-Free Sequences, 2025, abstract](https://cris.bgu.ac.il/en/publications/secure-optimizations-on-ethereum-bytecode-jump-free-sequences-2/)
  reports certification in Coq and defects in superoptimizers.
  Adopt validation of the entire sequence. Its EVM semantics and gas
  costs cannot justify this rewrite.

## Contract and proof

Fresh aligned executable image, owned bytes, sign-extended i32 input,
any 64-bit a1. Lift one canonical mask followed by a separately supplied
continuation of zero through eight fixed-register instructions from
`RV64.step`. No jumps, memory, stack, asynchronous traps, timing,
intermediate register observations or absolute PC observations. Fall
through to the relocated end. No loader or live replacement authority.

Screen at 33 continuation bytes, lift at most eight prefix bytes with
the existing nine-byte guard. Require original fuel before selection.
Each form receives its word count plus the same continuation fuel n.
Both leave n minus the continuation word count. The VM mask alone uses
six steps and three slots. No VM interpretation of the caller.

`validity` makes refusal independent of registers. `accepted_iff`
excludes malformed, unsupported, oversized and underfunded inputs.
`inspect` compares final a0, a1 and spare fuel for scratch 0 versus 2,
separately for mask values 0 and 1. Before the first scratch overwrite,
SLT sends the probes to 0 and 1, so any other result agrees with one of
them. SLTI preserves membership in that pair of results. ADDI makes
scratch identical. Without an overwrite the final scratch values differ.
Conversely the cutoff and its predecessor realize both initial mask
values. Equivalence forces agreement at both probes (`inspect_iff`).
Checking scratch 0 versus 1 fails when a caller forces a0 to one,
compares it to scratch and resets scratch.

`fallthrough` composes actual byte lists. `link_optimal` proves successful
equal observations and the minimum linked bytes over **two** prefixes
of the same mask with the exact suffix fixed. Validation costs up to
four suffix runs, separate from execution. No claim of fewest probes,
best arbitrary code, latency, memory, energy or area.

## Bounded result

Lean 4.36.0 compiled each typed input, lifted its VM bits and linked the
emitted RV pair. The independent Python oracle rebuilds instruction
fields and evaluates six caller functions. QEMU 10.2.1 virt ran both
images on five inputs and three scratch values for each of six cutoffs
and six callers. All 1,080 executions matched. Across 36 images, always
keeping the pair costs 720 bytes, the conservative rule 672 and selection
648. Six savings came from reading a1 then erasing its effect.
Forcing SLTI on the 18 retained images changed 165 of 270 observations,
85 in a0. Lean also checked exact fuel, one short, 32/33/36 bytes,
truncation, changed register, unsigned comparison and return rejection.

Bounds meet here. Next test ordered Pareto aggregation on offline
review candidates, including lost tradeoffs under first-only reduction.

## Independent replay

Reuse the local RV64 register dump harness with Python assertions enabled.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Link
lake env lean -DwarningAsError=true tests/RecompileRV64Link.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileRV64Link.lean | python3 -c "$(sed -n '/^mask = /,/^cases = /p' spec/RecompileRV64.md | sed '$d'; sed -n '/^```python$/,/^```$/p' spec/RecompileRV64Link.md | sed '1d;$d')"
~~~

```python
import json, struct, subprocess, sys

def pack(*words):
    return struct.pack('<' + 'I'*len(words), *words)

def load_t(t):
    return pack((t & 4095) << 20 | 11 << 7 | 19)

def cmp(k):
    return pack((k & 4095) << 20 | 10 << 15 | 2 << 12 | 10 << 7 | 19)

read = pack(11 << 20 | 10 << 15 | 2 << 12 | 10 << 7 | 51)
reset = load_t(-2048)
tails = [b'', reset, read+reset, read+reset+cmp(2),
         cmp(1)+read+reset+cmp(1), cmp(1)*7+load_t(2047)]

def oracle(i,y,t):
    return [(y,t), (y,-2048), (int(y<t),-2048), (1,-2048),
            (int(1-y>=t),-2048), (1-y,2047)][i]

rows = [json.loads(line) for line in sys.stdin]
assert len(rows) == 36
cases = []
base = conservative = linked = wrong = changed_a0 = 0
for j,(k,b,d,n,results) in enumerate(rows):
    i = j % 6
    assert k == [-64,-1,0,1,2,63][j//6] and len(results) == 15
    pair = load_t(k)+read+tails[i]
    one = cmp(k)+tails[i]
    assert bytes(b) == pair and bytes(d) == (one if i%2 else pair)
    assert n == len(d)//4+3
    base += len(b)
    conservative += len(one if i in [1,5] else pair)
    linked += len(d)
    for r,(a,s) in enumerate(results):
        x = [-(1<<31),k-1,k,k+1,(1<<31)-1][r//3]
        t = [-1,1,100][r%3]
        y = int(x < k)
        assert (a,s) == oracle(i,y,k)
        for code in [b,d]:
            cases.append((x,load_t(t)+bytes(code),a,s))
        if i%2 == 0:
            u,v = oracle(i,y,t)
            cases.append((x,load_t(t)+one,u,v))
            wrong += (a,s) != (u,v)
            changed_a0 += a != u
for j in range(0,len(cases),24):
    replay(cases[j:j+24])
print(len(cases), base, conservative, linked, wrong, changed_a0)
```
