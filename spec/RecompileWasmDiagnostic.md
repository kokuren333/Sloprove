# 2026-12-15 · Locating bounded Wasm refusals

**Question.** Can an entry checker distinguish an unsupported opcode from
source stack, magnitude and fuel failures without changing any decision,
output byte or fuel assignment?

**Hypothesis.** Every policy-permitted lifted refusal has a first failing
instruction in positions 0 through 80. Removing position 80 loses a real
failure. Changing only the slot limit from three to four should admit the
deeper of two equal-size sums with the same result and fuel.

## Primary evidence checked 2026-12-15

- [wasmparser 0.261.0 FuncValidator](https://docs.rs/wasmparser/0.261.0/wasmparser/struct.FuncValidator.html#method.op)
  takes an operator with its binary offset. Its operand_stack_height
  measures the whole function stack. Use positions and whole-stack
  observations, with separate units for grammar and replay. Static
  validation gives no bound on the absolute integer values observed here.
- [WABT opcode.def, main, lines 136–137](https://raw.githubusercontent.com/WebAssembly/wabt/main/include/wabt/opcode.def)
  assigns identical two-i32 input and one-i32 output types to 0x6a and
  0x6b. Replace just the last add with sub as a controlled valid negative.
  Reject a byte search for 0x6b because it also encodes the literal −21.
- [Core 3.0 validation, unreachable](https://webassembly.github.io/spec/core/valid/instructions.html#unreachable)
  permits stack polymorphism. This rules out generalizing the straight-line
  operand model to arbitrary valid functions.

## Universal guarantees

Recompile.Wasm.Wide.Diagnostic.diagnose checks policy, then Scan.lift,
then checked depth-counted source execution and one canonical proposal.
An unsuccessful lift permits a bounded explanatory pass. unsupported_sound
certifies a foreign opcode at a zero-based instruction-body **byte** offset
after complete lexical units in the exact frame. It makes no claim of
validity or earliest structural error. Other syntax refusals include
padding, malformed expressions and wide leaves in sums.

lift_eq, replay_eq and diagnose_eq erase to Wide.lift, replay and
Wide.recompile for all inputs. instruction_sound uses AxiomVM.exec
from empty stack and environment. Every earlier prefix continues in range.
The reported zero-based VM **instruction** produces the exact trap,
runs out of fuel, or produces a top magnitude above the ceiling.
refusal_complete excludes internal errors on permitted lifted refusals.
positions_iff proves L = U = 81 positions for a uniform contiguous
diagnostic range, gap zero. Forty-one zeros in a left spine with fuel 80
reach the last position. This bounds the index space only.

## Product and evaluation handoff

Owned 43-byte sources under three slots, magnitude 20000 and 81 VM steps.
Peaks describe the complete arithmetic trace ignoring admission limits.

| Instruction bytes | Slots | Peak magnitude | f() | Decision |
| --- | ---: | ---: | ---: | --- |
| 4101410241036a6a41046a | 3 | 10 | 10 | accept |
| 41014102410341046a6a6a | 4 | 10 | 10 | stack at 3 |
| 4101410241036a6a41046b | 3 | 6 | 2 | opcode 107 at byte 10 |
| 41ff3f41ff3f6a41ff3f6a | 2 | 24573 | 24573 | magnitude at 4 |

Both sums of 10 yield frame [65,10] at four slots. The 34-byte minimum
follows from Wide.encode_minimum. Seven steps become one and assigned
fuel falls to 75, preserving 74 spare. Subtracting 8191 via a final
addition to the large sum brings the answer to 16382 yet still fails at 4.
No automatic retry, fallback authorization or policy change follows.

Lean 4.36.0 and Node v26.13.1 agreed on 362 cases against the existing
option baseline and independent stack oracle. All sources and 58 accepted
outputs matched independently assembled bytes before validation and
execution. Refusals comprised 104 fuel, 44 stack, 96 magnitude and 60
opcode cases. Separate Lean guards cover policy, immediate aliases,
bad lengths, truncation, padding and size. These are fixture checks.
Engine correctness, CLI behavior, elapsed time, memory, energy and area
remain unproved.

**Next.** Expose both position units distinctly in a consuming CLI.
Rotate research to offline review reuse with changed costs and rare
exceptions, including the cost of fetching the original evidence.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWasmDiagnostic
lake env lean -DwarningAsError=true src/AxiomLang/RecompileWasmDiagnostic.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileWasmDiagnostic.lean
lake env lean -DwarningAsError=true tests/RecompileWasmDiagnostic.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompileWasmDiagnostic.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWasmDiagnostic.md | sed '1d;$d')"
~~~

## Independent fixture oracle

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n').map(s=>JSON.parse(s));
const counts = {};
let cursor = 0;
function literal(x) {
  const a = [65];
  for (;;) {
    const b = x & 127;
    x >>= 7;
    if (x === (b & 64 ? -1 : 0)) return [...a,b];
    a.push(b | 128);
  }
}
const head = [...Buffer.from('0061736d010000000105016000017f03020100070501016600000a','hex')];
const frame = a => [...head,a.length+4,1,a.length+2,0,...a,11];
function run(actual, expected, v) {
  assert.deepEqual(actual,expected);
  const b = Uint8Array.from(actual);
  assert.ok(WebAssembly.validate(b));
  assert.equal(new WebAssembly.Instance(new WebAssembly.Module(b)).exports.f(),v);
}
function check(ops,depth,peak,value,slots,cap,fuel) {
  const [src,s,a,f,why,out,k] = rows[cursor++];
  assert.deepEqual([s,a,f],[slots,cap,fuel]);
  const body = ops.flatMap(x=>x==='+'?[106]:x==='-'?[107]:literal(x));
  run(src,frame(body),value);
  const stack = [];
  let hi = 0, mag = 0, fault = ops.includes('-') ? 'opcode 10 107' : '';
  for (const [i,x] of ops.entries()) {
    if (typeof x === 'number') stack.push(x);
    else {
      const r = stack.pop(), l = stack.pop();
      stack.push(x==='+' ? l+r : l-r);
    }
    const m = Math.abs(stack.at(-1));
    hi = Math.max(hi,stack.length);
    mag = Math.max(mag,m);
    fault ||= i>=fuel ? 'fuel '+i : stack.length>slots ? 'stack '+i :
      m>cap ? 'magnitude '+i+' '+m : '';
  }
  assert.deepEqual([hi,mag,stack],[depth,peak,[value]]);
  assert.equal(why,fault || 'accepted');
  const key = why.split(' ')[0];
  counts[key] = (counts[key] || 0)+1;
  if (fault) assert.deepEqual([out,k],[[],0]);
  else {
    run(out,frame(literal(value)),value);
    assert.equal(k,fuel-ops.length+1);
  }
}
for (const fixture of [
  [[1,2,3,'+','+',4,'+'],3,10,10],
  [[1,2,3,4,'+','+','+'],4,10,10],
  [[1,2,3,'+','+',4,'-'],3,6,2],
  [[8191,8191,'+',8191,'+'],2,24573,24573],
  [[8191,8191,'+',8191,'+',-8191,'+'],2,24573,16382],
  [[8192],1,8192,8192]
]) for (const s of [2,3,4]) for (const a of [9,10,20000,24573])
  for (const f of [0,3,6,7,81]) check(...fixture,s,a,f);
for (const f of [80,81]) check([0,...Array(40).fill([0,'+']).flat()],2,0,0,2,0,f);
assert.equal(cursor,362);
assert.equal(rows.length,cursor);
console.log({cursor,counts});
```
