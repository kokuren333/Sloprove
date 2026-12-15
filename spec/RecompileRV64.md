# 2026-12-15 · RV64I signed masks with observable scratch state

**Question.** Can the same typed threshold that produced VM bits and
Wasm bytes be recovered from an owned RV64I block and recompiled to one
word? Predict four bytes when a1 is dead and eight when the original
pair's a1 write is required. A result-only comparison should miss this
difference on every test with initial a1 = 100.

## Evidence and decision

Checked 2026-12-15.

- The [unprivileged ISA, 20260120](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
  specifies signed 12-bit immediates and signed SLTI. The
  [RV64I register invariant](https://docs.riscv.org/reference/isa/v20240411/_attachments/riscv-unprivileged.pdf#page=58)
  motivates sign-extending i32 arguments. Checked opcode and funct fields
  against [riscv-opcodes rv_i](https://raw.githubusercontent.com/riscv/riscv-opcodes/master/extensions/rv_i)
  lines 19–21 and 28. Reject SLTIU even though it shares the immediate layout.
- [CompCert RISC-V Asmgenproof](https://raw.githubusercontent.com/AbsInt/CompCert/master/riscV/Asmgenproof.v)
  lines 420–439 relate translated code at the PC and register agreement.
  Use an explicit register contract at block boundaries. No simulation of
  surrounding code here. [LLVM report 199386, May 2026](https://github.com/llvm/llvm-project/issues/199386)
  describes a different sign-extension failure in bswap mask construction.
  Test all 64 result bits and wrong input extension independently. No
  claim about LLVM lowering this expression.

## Scope and proof

Use `Mask.source` at cutoffs −64 through 63. The baseline loads the
cutoff with ADDI a1,x0,k then runs SLT a0,a0,a1. SLTI a0,a0,k leaves
a1 unchanged. Signed i32 a0, arbitrary 64-bit a1. No addition can
overflow with x0 and this immediate. Both return 0 or 1 in a0.
Assume fresh aligned entry, readable executable code, fallthrough at
the new end, no interrupts, unobserved timing and instruction trace.
No data memory, stack or other register accesses in the blocks. The
caller must establish scratch liveness. No host admission or live patch.

`recompile_iff` requires one exact block and sufficient initial fuel.
Read at most nine bytes. Reject unsupported inputs including valid
instructions outside the grammar. Keep either form if a1 is observed.
For spare s use s+2 for the pair and s+1 for the single. AxiomVM needs
s+6 and at least three slots with one integer input. No hardware fuel
or trap translation. A refusal authorizes nothing.

`minimum` covers all finite sequences of these three fixed-register
instructions with any signed 12-bit immediates. At (2,100) the result
must change a0. A live pair must also change a1. Each instruction
writes at most one register. `exec_charge` relates exact consumption
to bytes. This leaves compressed instructions, other registers, loader
correctness, runtime latency, memory, area and energy open.

## Replay and result

Lean compiled source to VM bits, lifted them, emitted and recompiled the
pair, and compared VM, local Wasm and RV results. Across 128 cutoffs and
five inputs each (i32 extrema, below, equal, above), QEMU 10.2.1
returned all 1,280 expected register pairs. Every a0 agreed and all
640 scratch values differed between forms. Code totals were 1,024
versus 512 bytes across cutoffs. Eleven unsupported artifacts failed
lifting. At cutoff zero, −1 gave one, while zero extension and unsigned
comparison each gave zero. These are bounded observations.

The replay rebuilds fields independently, uses the sign bit of the
exact difference as oracle and loads only checked fixture words and
a register dump harness into emulated RAM via the
[generic loader](https://www.qemu.org/docs/master/system/generic-loader.html).
Run Python with assertions enabled. Next bound hosted preflight before
considering combined runtime budgets.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64
lake env lean -DwarningAsError=true tests/RecompileRV64.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileRV64.lean | python3 -c "$(sed -n '/^```python$/,/^```$/p' spec/RecompileRV64.md | sed '1d;$d')"
~~~

## Independent emulator replay

```python
import json, struct, subprocess, sys

rows = [json.loads(line) for line in sys.stdin]
assert len(rows) == 128
mask = (1 << 64) - 1

def replay(cases):
    # UART in x5. Call a common register dumper after each inline block.
    code, calls, expected = [0x100002b7], [], bytearray()
    for x, block, a, t in cases:
        if x == -(1 << 31):
            code.append(0x80000537)
        elif x == (1 << 31)-1:
            code.extend([0x80000537, 0xfff54513])
        elif x == 0xffffffff:
            code.extend([0xfff00513, 0x02055513])
        else:
            assert -2048 <= x < 2048
            code.append((x & 4095) << 20 | 0x513)
        code.append(0x06400593)  # a1 = 100
        code.extend(w for w, in struct.iter_unpack('<I', bytes(block)))
        calls.append(len(code))
        code.append(0)
        expected.extend(struct.pack('<QQ', a, t & mask))
    code.extend([0x001002b7, 0x00005337, 0x55530313, 0x0062a023])  # virt test exit
    for i in calls:
        offset = 4 * (len(code)-i)
        assert 0 < offset < 2048
        code[i] = (offset >> 1) << 21 | 0xef
    for r in [10, 11]:
        for _ in range(8):
            code.extend([r << 20 | 0x28023, 8 << 20 | r << 15 | 0x5013 | r << 7])
    code.append(0x8067)
    args = 'qemu-system-riscv64 -machine virt -bios none -display none -serial stdio -monitor none -nic none'.split()
    for i, w in enumerate(code):
        args.extend(['-device', f'loader,addr={0x80000000+4*i:#x},data={w:#x},data-len=4'])
    actual = subprocess.check_output(args, timeout=5)
    assert actual == expected, (len(actual), len(expected), actual[:32], expected[:32])

cases = []
for i, (k, b, d, ys) in enumerate(rows):
    assert k == i-64 and len(ys) == 5
    imm = (k & 4095) << 20
    assert bytes(b) == struct.pack('<II', imm | (11<<7) | 19,
        (11<<20) | (10<<15) | (2<<12) | (10<<7) | 51)
    assert bytes(d) == struct.pack('<I', imm | (10<<15) | (2<<12) | (10<<7) | 19)
    for x, y in zip([-(1<<31), k-1, k, k+1, (1<<31)-1], ys):
        assert y == ((x-k) >> 32 & 1)
        cases.extend([(x,b,y,k), (x,d,y,100)])
for i in range(0, len(cases), 40):
    replay(cases[i:i+40])
zero = rows[64][2]
replay([(-1, zero, 1, 100), (0xffffffff, zero, 0, 100), (-1, [19,53,5,0], 0, 100)])
print(len(cases), 'block executions plus 3 signedness controls')
```
