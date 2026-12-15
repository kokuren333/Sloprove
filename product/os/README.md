# Sloprove OS offline RV64I planner

For typed application proposals and the cooperative scheduler replay, start
with [COUNT_LT](APP.md). This page describes the lower-level rv1 planner.

From the repository root, use Python 3.8+ and the installed Lean 4.36.0
on PATH. The launcher builds ten local imports under a temporary directory
in writable `product/` on each invocation. It uses no model or network.

```sh
task=rv1:00000001:930570003325b500:dead:2
python3 -B product/os/plan.py "$task"
printf '%s\n' "$task/13257500:1" | python3 -B product/os/plan.py "$task" --proposal
```

Both select `{"hex":"13257500","fuel":1}`. The first reports `matched: null`
and the second `matched: true`. Run `python3 -B product/smoke.py` for
positive and negative cases, including the [runtime fixture](contract.json).

## Input

`plan.py TASK [--proposal] [--rollback]` accepts flags in this order.
The caller owns the task and flags. Supply only raw proposal data on
standard input, never interpolated shell commands or model-selected flags.

- `TASK` is 36 ASCII bytes, `rv1:GENERATION:930570003325b500:SCRATCH:FUEL`.
  Use eight lowercase hex digits for the generation. Change it when the
  task is superseded. The planner stores no history. The entire task
  string binds the proposal. `SCRATCH` is `dead` or `live` for a1.
  Only fuel 2 admits the pair. A single digit 0 or 1 tests exhaustion.
- With `--proposal`, supply one finite `TASK/HEX:FUEL` then EOF. Allow
  one optional final LF. The maximum is 56 bytes including LF, with
  byte 57 used to detect overflow. An open stream can block until EOF.
  Use 8 or 16 lowercase hex digits in little-endian byte order and
  one decimal fuel digit at most 2. No spaces, extra lines or fields.
  Without this flag stdin is ignored.
- `--rollback` injects a local veto after checking. Only the admitted
  original pair and its original fuel are returned. No guest code runs
  and there is no second publication or persistent cache.

## Reading one JSON report

| Exit | Status | Consumer action |
| --- | --- | --- |
| 0 | `accepted` | Read the selected Lean plan. |
| 1 | `refused` | Record `reason`. Only the deterministic fallback in `plan` is offered. |
| 2 | `refused` | No plan. Check the task, budget and invocation. |

`selection` is `reference` for the reduced block, `original` for live a1,
`rollback` for a veto or `none` when `plan` is null. `matched` records
exact proposal agreement before a veto. It is null if absent or unchecked.
Proposal errors take precedence over `rollback` in `reason`. A bad proposal
alone leaves the zero-model choice intact. A bad task cannot be rescued.
Build or process failures can lack JSON. Discard missing or inconsistent
reports and independently recheck the task and plan before any use.

## Scope and trust

The fixed source loads 7 into a1 and compares signed a0 against a1.
[Lean](Plan.lean) compares the task bytes to the canonical pair from
`RV64.emit`, calls [RV64.recompile](../../src/AxiomLang/RecompileRV64.lean)
and checks the proposed bytes and assigned fuel against its exact output.
The single SLTI leaves a1 unchanged. When a1 is live, the pair must remain.
The caller must establish fresh aligned entry, owned executable bytes,
sign-extended i32 input, correct a1 liveness, relocated fallthrough,
unobserved steps and timing, and no interrupts.

[recompile_sound](../../proofs/AxiomProofs/RecompileRV64.lean) covers the
[restricted block model](../../spec/RecompileRV64.md) under those assumptions.
The task, transport, CLI, liveness assertion, veto and runtime remain outside
the proof. No execution authority, boot, loading or patching is provided.
The 8 → 4 code bytes and 2 → 1 modeled instructions exclude dispatch,
checking, rollback, reuse, image layout and RAM. Net gain is unmeasured.
