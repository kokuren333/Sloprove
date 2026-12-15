# Verify and benchmark single entry RV64 predicate reuse and recovery

2026-12-15. Reviewed the supplied preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md), pinned runtime and sibling evidence.
Independently checked both primary sources before editing.

- [PostgreSQL 18 ExecMemoize](https://raw.githubusercontent.com/postgres/postgres/REL_18_STABLE/src/backend/executor/nodeMemoize.c)
  lines 720–779 purge incomplete results, mark a stored single row
  complete when `singlerow` holds and enter `MEMO_CACHE_BYPASS_MODE` on
  storage failure. Here one Boolean completes a call. Set valid only
  after checking the full result, and evict before replacing the key.
- [SQLite sqlite3_get_auxdata and sqlite3_set_auxdata](https://sqlite.org/c3ref/get_auxdata.html)
  associate auxiliary data with an argument. Even the next read may
  return NULL after allocation failure. Argument changes and statement
  reset can discard it. PostgreSQL caches completed query results.
  SQLite permits optional helper state. Use exact input equality and
  make every miss independently executable. Neither proves RV64 reuse.

## One entry in the disposable guest

**Partial integration. Keep fixed compact.** Reuse lost 6279 to 5312
guest instructions. Even 64 warm hits cost 916 against 788. Keep the
existing v1 alphabet and acceptance workloads frozen. This experiment
is a fixed internal control, separate from the synthesized period.
Reject multi-entry LRU for this predicate since even perfect hits lost.
The reported sibling memo proofs were absent here.

[Memo](Memo.lean) uses the existing Sloprove single on misses and tests
every result against signed intent. [Proof](Proof.lean) establishes
`Memo.scan_exact` for arbitrary scratch, streams and valid initial
entries. It gives the filter length, [adjacent equality mask](Intent.lean)
and a valid final entry with the last key, unchanged on empty input.
`evicted` covers the old key after replacement. `bad_hit` rejects a wrong
matching result at the head. `retry_exact` and `retry_refused` establish
the abstract publication decision and invalidation on a full pair retry
or missing or incorrect retry. They assume a veto and do not verify
the assembly control flow, register integrity or delivery of effects.

[Replay](Replay.lean) compares cold and warm counts with typed intent
and emits both masks for independent host checks. [Guest](guest.py)
keeps validity, full key and result in a2 through a4 within one bound
image and row. This depends on the exact linked blocks preserving those
registers and t1. A hit skips the block but still pays for the caller's
SLTI oracle, comparison and branches. A miss invalidates the old key,
executes compact and stores only a checked result. Reset clears valid.
No added stack bytes. No reuse across boots or change of predicate.

Both [commands below](#result-and-reproduction) passed. After training,
two independent timed builds and boots per mode agreed on all guest
metrics. A separate audit checked every hit position. The four rows
were held out of synthesis. Counts and cold/warm hits were as follows.

| Row | Count | Cold hits | Warm hits |
|---|---:|---:|---:|
| 6 6 7 7 6 6 | 4 | 3 | 4 |
| 6 7 6 7 6 7 | 3 | 0 | 0 |
| min min 0 max −1 −1 max max | 5 | 3 | 3 |
| 64 copies of 6 | 64 | 63 | 64 |

The extrema row includes max and −1 with equal low words and opposite
results. On the first row the first 6 after the pair of sevens misses
because 7 displaced 6. The diagnostic comparison used the same Pareto
test over all 16 phases, totals, image, reservation and two host samples.
The timed third batch flips the private sum equally for all modes and
charges the full retry. Generated includes training once. Host times
below are from the explicit CLI run and include Lean replay, building,
binding, boot and validation. See [coverage](coverage.json) for phases.

| Mode | Image B | Reserved B | Guest total | Host ms |
|---|---:|---:|---:|---|
| Reference | 2568 | 6672 | 5648 | 914, 820 |
| Compact | 2576 | 6672 | 5312 | 869, 892 |
| Hot | 2600 | 6704 | 6236 | 898, 961 |
| Generated | 2713 | 6816 | 8321 | 1760, 1788 |
| One entry | 2680 | 6784 | 6279 | 908, 927 |

Six separate UART boots tested the first row in 2929 ms including
builds and checks. Reset before batch four returned the hit mask from
43 to 42. Flipping key 6's retained bit from 1 to 0 before batch three
caused veto on index zero. The guest cleared valid, finished the oracle
and retried all six through the pair. The correct retry gave four
commits totaling 16 with reuse disabled. Changing retry 4 to 5 instead
gave exit 1 with exactly two commits totaling 8 and no third publication.
Both fault images used 1696 B and reserved 5792 B. Rebooting the bound
clean ELF reproduced the original trace. These specific corruption
probes include UART and are excluded from timed comparisons.

Smoke also rejected the v1 symbol `memo`, six invalid fixture settings
and both crossed fault bindings. A separate host test rejected eight
altered trace or exit cases and three wrong hit masks. No model ran.
No persistent update, hardware speedup or OS security result follows.

## Earlier generated plan recovery

2026-12-15. The previous fault design drew on two sources.

[SQLite testing §§3.3–3.4](https://www.sqlite.org/testing.html) adds
failures during recovery. [Linux 5.15 fail-nth](https://docs.kernel.org/5.15/fault-injection/fault-injection.html)
distinguishes pending from fired faults. Record both sides of the private
sum changes on batch three and its sole retry. No kernel injection.

[Smoke](smoke.py) freezes the generated plan before replay in the
disposable guest. Three audit images repeat `[min, 6, 7, max]` up to
four times. Only the first four compact slots are reached here.
Longer rows also exercise reference slots. The fixed probe mode is
bound to the checked request and ELF. A v1 proposal naming a probe
and both crossed single and compound bindings were refused.

| Probe | Private candidate | Private retry | Retries | Commits | Total | Refused | QEMU exit |
|---|---|---|---:|---:|---:|---|---:|
| Clean | Unmodified | None | 0 | 4 | 8 | No | 0 |
| Single | 2 → 3 | 2 → 2 | 1 | 4 | 8 | No | 0 |
| Compound | 2 → 3 | 2 → 3 | 1 | 2 | 4 | Yes | 1 |

Mismatch disables the plan and retries all four inputs through the
pair. Single recovery used reference for batch four. Only the exact
compound UART trace plus exit 1 passes that check. Both fault images
measured 1585 B with 5696 B reserved. Two boots per case agreed,
including the clean ELF rechecked after both faults. Earlier host
checks refused six invalid configurations and nine trace or exit
changes. Timed and audit bindings are recorded separately.

## Result and reproduction

Run from the repository root with Python 3.10+, Lean 4.36.0, clang-21, ld.lld,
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

[Build](build.py) compiled 16 import modules with warnings as errors and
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

[Smoke](smoke.py) retained 20 earlier plan and context refusals including a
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
| Reference | 2048 | 6144 | 5622 | 855 | 852 | 1562 | 852 | 843, 896 |
| Compact | 2056 | 6160 | 5282 | 791 | 788 | 1498 | 788 | 917, 935 |
| Hot | 2080 | 6176 | 6217 | 983 | 980 | 1690 | 916 | 896, 947 |
| Generated | 2193 | 6304 | 8253 | 1434 | 1364 | 2074 | 916 | 1780, 1816 |
| Compact then reference | 2193 | 6304 | 7840 | 1398 | 1364 | 2074 | 916 | 952, 928 |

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
profile setup including repeat boot. The explicit run took 56.661 s
inside run including 18.487 s common proof and emitter work, controls,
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
Keep JSON on the server. The pinned console still lacks that staging hook.
Do not promote reuse for this comparison. Before a second workload,
research should connect the reported rolling count proofs to a full
signed window rescan after veto and reset. Check the pinned tree for
that transform before use.
No sibling change is assumed present. No deployment or persistent update.
