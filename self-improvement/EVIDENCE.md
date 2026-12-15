# Check RV64 refusal when a generated plan and its retry both fail

2026-12-15. Reviewed the supplied preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md), pinned runtime and sibling evidence.
Independently checked both primary sources before editing.

- [SQLite testing §§3.3–3.4](https://www.sqlite.org/testing.html) checks
  transaction completion or rollback after simulated crashes and adds
  I/O or allocation failures during recovery. Apply the second failure
  to the sole reference retry. Check the complete committed prefix.
  SQLite's storage tests offer no guarantee about volatile registers.
- [Linux 5.15 fault injection, proc entries and fail-nth](https://docs.kernel.org/5.15/fault-injection/fault-injection.html)
  targets the Nth eligible call in a task. Reading zero indicates injection,
  a positive value means it is pending. SQLite motivates which failures to
  combine. Linux motivates checking that each actually fired. Record both
  sides of each private sum change on batch three. No kernel injection
  facilities were used. Neither source proves the caller correct.

## Recovery result

**Partial integration. Fixed compact retained.** The generated plan lost
8253 to 5282 guest instructions including training. The server checks a
typed source, observes a guest profile, synthesizes a periodic plan and
evaluates it in a disposable guest. The pinned guest boots separately.
Its console lacks staging and activation for checked periods and signed
streams. The new test covers refusal in the disposable caller only.

[Smoke](smoke.py) freezes the generated plan before replay. Three audit
images repeat the row `[−9223372036854775808, 6, 7, 9223372036854775807]`
up to four times. Only the first four compact slots are reached here.
Longer benchmark rows also exercise reference slots. The test fixes the
fault position and binds the probe mode to the checked request and ELF.
Random faults would obscure reproduction. Proposal-controlled settings
would change the test itself. A v1 proposal naming a probe and both
crossed single and compound bindings were refused.

| Probe | Private candidate | Private retry | Retries | Commits | Total | Refused | QEMU exit |
|---|---|---|---:|---:|---:|---|---:|
| Clean | Unmodified | None | 0 | 4 | 8 | No | 0 |
| Single | 2 → 3 | 2 → 2 | 1 | 4 | 8 | No | 0 |
| Compound | 2 → 3 | 2 → 3 | 1 | 2 | 4 | Yes | 1 |

[Guest](guest.py) reports completed item counts, the compact dispatch
mask, private values, each commit and the final register state over UART.
On a mismatch it disables the plan and retries all four inputs through
the original pair. Single recovery committed once for that batch and
used reference for batch four. A second mismatch emitted a refusal and
took the failure exit before any third commit. Only an exact compound
trace plus exit 1 passes that check. Both fault images measured 1585 B
with 5696 B reserved. All three traces repeated exactly across two boots
each, including the same clean ELF rechecked after both fault cases.
These six diagnostic boots took 2871 ms including builds and checks in
the explicit run. UART instrumentation stays outside Pareto comparisons.

A separate host check refused six invalid fixture configurations and
nine synthetic trace or exit changes including missing flips, an extra
commit and a false success. No persistent state, crash durability,
arbitrary fault tolerance or guest recovery theorem follows. The timed
binding previously printed the later audit digest. Both bindings now
appear separately in the log and [coverage](coverage.json).

## Result and reproduction

Run from the repository root with Python 3, Lean 4.36.0, clang-21, ld.lld,
llvm-nm, llvm-objcopy and qemu-system-riscv64 10.2.1.

```sh
python3 -B self-improvement/smoke.py
python3 -B self-improvement/smoke.py --app '1:i64:bool:x<7' --threshold 7 --proposal '{"v":1,"task":"count_lt","threshold":7,"plan":["compact","reference"]}' -9223372036854775808 6 7 9223372036854775807
```

Both passed with count 2 and one final publication. The second command
uses a hand-written two-slot example from the published AI harness
handoff. No model ran. Identity, cost and total tokens including
instructions, retries and repairs are unknown. Source bytes alone do
not measure token savings or held-out model success.

- The independent requirement is threshold 7 and 1–64 signed decimal
  i64 samples of at most 19 digits plus optional minus. Omit both for
  the four default samples shown. Unsupported requirements and duplicate
  CLI options exit 2 before boot.
- The app is exactly 14 ASCII bytes. Version 1 declares signed i64 input
  x and Boolean output. Only the one-digit comparison can reach inference.
  The only admitted spelling is shown above. No recursive syntax, effects,
  addresses, permissions, budgets or executable payloads are accepted.
- The optional host plan remains a separate compact UTF-8 JSON object
  up to 512 bytes with exactly the four fields shown. Bound containers
  to one object and one list before JSON decoding. Reject duplicates,
  stale versions and unknowns. Use 1–8 compact or reference symbols,
  repeating from position zero per stream. Only a length and eight padded
  IDs (0 reference, 1 compact) and read-only rows enter the trial image.
  The pinned guest receives neither envelope. Invalid offers retain the
  fixed app and compact selection. Tool failures abort selection.

## Checked path and refusal

The earlier [CEL phases](https://cel.dev/overview/cel-overview) comparison
informed the fixed type environment and repeated evaluation.
[in-toto Statement v1](https://github.com/in-toto/attestation/blob/main/spec/v1/statement.md)
matches subjects by digest. Check intent separately since an intact ELF
can encode the wrong comparison. Local binding supplies no authentication
or protection against replay of the identical request.

[Intent](Intent.lean) independently filters signed registers below seven.
[Stream](Stream.lean) builds AxiomLang.Raw.lt of variable zero and a literal,
calls infer in the single integer context and requires a Boolean via expect.
It extracts the cutoff from the inferred expression's erasure, checks seven
and constructs a Mask. [Proof](Proof.lean) proves the inferred shape and
the exact expression and mask on every success. It proves acceptance and
refusal given decoding to seven and eight respectively. Literal parser
examples are executable checks. No general parser correctness claim.

The upstream Meets result assumes sign-extended i32. Here typed_block
uses the two exact little-endian blocks on every signed 64-bit register
with arbitrary incoming a1. The pair writes seven to a1 and the single
preserves it. Replacement requires fresh calls with a1 dead and source
fuel two, reduced to one. typed_count connects the inferred predicate to
the periodic run for every stream, starting position and scratch sequence.
Predicate fuel is n to 2n words for n calls, excluding return and caller.
See [coverage](coverage.json) for the proof inventory and limits.

[Build](build.py) compiled 15 import modules with warnings as errors and
ran the read-only [emitter](../runtime/Emit.lean) with its malformed,
liveness, cutoff and fuel checks. [Replay](Replay.lean) recomputes the
pair and rewrite from the inferred mask and compares the stream result
with both the typed filter and fixed intent. Python checks those results
and the block bytes 930570003325b500 and 13257500 against independent
constants. The linker checks cover symbols, return instructions, rows,
slot IDs and memory reservation. Before every boot the host checks the
ELF SHA-256 and context binding, including snapshot, fixed task, threshold,
policy, original source, exact plan bytes, liveness, fuel, rows and mode
including fault and audit settings. This assumes a trusted local build
directory and tools through QEMU's file open.

[Smoke](smoke.py) refused 20 plan and context controls including a
180-level array, nine unsupported source strings and six invalid requirements.
On the two-slot audit image it refused nine updates covering a changed
SLTI immediate (seven to six), stale policy, live a1, short fuel, wrong
plan threshold, reversed slots, changed samples, changed app and fault
setting. The original image replayed with identical output. Lean separately
refused the well-typed eight. An explicit app with cutoff eight and a valid
plan fell back to compact on 6,7,8 with count 1 once. Duplicate app, plan
and requirement options and explicit threshold eight each exited 2.

A separate one-batch fault image flipped the low bit of the completed
private sum. The guest discarded it, retried via the reference pair once
and published 2 once. These controls test
specific faults. CLI parsing, synthesis, binding, compilation and linking
tools, dispatcher, recovery, OS security and timing remain outside Lean.

## Measurements

The former lane C fixture failed the file policy. [Guest](guest.py)
now generates a fixed RV64IM caller with counter reads for temporary
assembly alongside the existing block wrappers. No C fixture is needed.
The pinned boot and linker are unchanged. Two original small-kernel boots
agreed on checksum 4320, 32 commits and one veto. Reference, hot, rollback
and fixed cost 66504, 59380, 64283 and 58314. The full console suite and
repository verification gate remain external.

Training rows of lengths 3, 5 and 8 produced visits 3,3,3,2,2,1,1,1.
[Synthesis](plan.py) takes the last occupied position as the period end
and specializes positions seen twice or more. It produced five compact
then three reference slots. This composes existing blocks in a new order.
The hot baseline only switches after a batch. The two-slot offer is
supplied data. Neither baseline selection nor that offer counts as synthesis.

The explicit CLI run froze plans before benchmarking 4, 17 and 64 items.
Each row starts cold, reuses state, faults on batch three and runs again.
Each produced four commits with exactly one retry and correct cumulative
counts. Instrumented builds checked per-item dispatch and the return to
reference for periodic and hot modes on batch four. Timed builds omit
mask tracing. The hot control uses reference as the Lean count oracle.

| Mode | Image B | Reserved B | Guest total | 64 cold | Warm | Fault | After fault | Host ms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Reference | 2048 | 6144 | 5622 | 855 | 852 | 1562 | 852 | 874, 807 |
| Compact | 2056 | 6160 | 5282 | 791 | 788 | 1498 | 788 | 887, 888 |
| Hot | 2080 | 6176 | 6217 | 983 | 980 | 1690 | 916 | 928, 900 |
| Generated | 2193 | 6304 | 8253 | 1434 | 1364 | 2074 | 916 | 1828, 1876 |
| Compact then reference | 2193 | 6304 | 7840 | 1398 | 1364 | 2074 | 916 | 886, 931 |

Require repeated identical guest measurements, no increase in any of
twelve phases, total including training, image or reservation, at least
one strict gain and both host samples below both control samples. Compare
with all fixed and hot controls. Offers also face the zero-model generator.
Synthetic gain, regression, overlap and tie tests passed. Neither periodic
plan qualified. Dispatch and checking outweighed the available savings.

Guest totals include activation, dispatch, checking, reuse, retry and
commit. Generated adds one 305-instruction profile (1944 B image, 6048 B
reserved). Boot and serial reporting are outside the counter intervals.
Reservation includes image, alignment, BSS and 4096 B stack, capped at
16384 B. The caller reserves a 160 B frame. No measured stack peak.
QEMU virt uses one TCG hart, 32 MiB RAM, no BIOS or NIC, a 12 s timeout
per boot and 60 s per other tool call. Host samples include typed Lean
replay for each mode, build, binding, boot and validation. Generated adds
profile setup including repeat boot. The explicit run took 39.290 s
inside run including 17.806 s common proof and emitter work, controls,
audits and final boot. Two samples give no reliable latency distribution.

## Prior result and handoff

2026-12-15. The earlier C caller measured generated 10062 versus compact
5330 and a three-slot offer 9688. Keep these historical figures separate
because the caller changed. [Zicntr §6.1](https://docs.riscv.org/reference/isa/v20260120/unpriv/counters.html)
defines per-hart deltas. [QEMU 10.2.1 CSR implementation](https://github.com/qemu/qemu/blob/v10.2.1/target/riscv/csr.c#L1161-L1190)
uses raw instruction counts under icount. Retain shift=0,sleep=off and
repeat boots. No physical speed, energy or MCU result follows.

Runtime should stage one bounded ID vector and a signed row at a fresh
boundary, reset slot position per stream, preserve the previous selection
through private validation and expose retry and publication counts.
On a second mismatch return the committed prefix and refusal together
before accepting more work. Replay the two-fault row above against that hook.
Keep JSON on the server. Research should prove exact repeated-input bit
reuse with invalidation and retry before an input-dependent second workload.
No sibling change is assumed present. No deployment or persistent update.
