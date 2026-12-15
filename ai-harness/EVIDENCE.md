# Bind offline AxiomLang predicate replay to the host policy version

2026-12-15 · Reviewed the preliminary comparison, [local research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md), pinned runtime and supplied lane
evidence. Independently checked both primary sources before editing.

- [Bazel Remote Execution API v2, Action fields 6 and 9](https://raw.githubusercontent.com/bazelbuild/remote-apis/main/build/bazel/remote/execution/v2/remote_execution.proto)
  includes the timeout in action identity. Otherwise a cached success
  could conceal a tighter limit. Optional salt separates cache namespaces.
  Bind replay to a host revision even when the same source emits the
  same bytes. Keep checking the actual budgets on reuse.
- [Wasmtime Engine::precompile_compatibility_hash](https://docs.wasmtime.dev/api/wasmtime/struct.Engine.html#method.precompile_compatibility_hash)
  gives a deserialization guarantee for precompiled binaries across
  engines with matching configuration hashes. Bazel distinguishes
  executions. Wasmtime checks binary compatibility. Neither establishes
  the caller's intent or RV64 eligibility. Reconstruct both blocks and
  check intent and scratch independently after the version check.

## Policy and replay

[Predicate.lean](Predicate.lean) stamps prepared artifacts with local
policy 2. Version 1 is a synthetic stale control. Keep source syntax
and host plan JSON at v1. A proposal cannot select a policy. Reject
a mismatched stamp before reconstruction or stream execution. Using
source version or byte equality alone would accept the stale copies.
The host must bump the constant when its policy changes.

Selection now checks a prepared offer before returning a result.
On failure it replays the explicit reference once under the same
current policy and intent. A second failure returns only a refusal.
Publication here means returning one complete list of seven bits
from a pure fixture. [Python](predicate.py) checks the exact outcome,
selected format, policy, both little-endian blocks and every bit.

| Cutoff seven control | Observed per run of four controls |
|---|---|
| Current compact | One result, four alerts |
| Only policy changed to 1 | Refused, no result |
| Stale offer and current reference | One explicit recovery, four alerts |
| Stale offer and stale reference | Both refused, zero results |

The deterministic and short compact model rows each passed all four.
Per arm, three offer refusals led to two reference attempts, one
reference refusal and one successful recovery. The two published rows
each returned 1,1,1,1,0,0,0. Additional guards refused a future stamp,
a changed pair, a changed single, changed source and wrong intent.
The controls reuse the original correct row without another model call
or score. A missed model row would leave its control result null.

## Reproduce offline

2026-12-16 · Final deterministic rerun passed with identical output.
Both commands passed from the repository root on Linux with Python
3.14.4 and Lean 4.36.0. The first needs no model. The second uses
only the installed LLAMA_COMPLETION and SLOP_TINY_MODEL files.

```sh
python3 -B ai-harness/smoke.py
python3 -B ai-harness/smoke.py --model
```

The launcher takes no external proposal and prints aggregate JSON.
[Coverage](coverage.json) records cases, limits and model digest.
Seven printable ASCII rows of 1–48 bytes per predicate batch, six
newline separators. Policy controls take one checked compact row.
Temporary Lean imports are removed. Lean uses two threads, 60 seconds
per call and 120 total. SmolLM2-135M-Instruct Q4_K_M, completion build
017c3a7, CPU only, two generation and two batch threads, context 512,
seed 42, temperature zero. At most 48 predictions per predicate, two
per hint, one per tokenizer probe. Zero model retries or repairs.

## Paired results

2026-12-15 · Unchanged prompts and cases. All 65 calls completed, 3121 input and
584 sampled tokens including probes. Wall time in main was 79.972 s
including preflight 0.349 s, probes 2.294 s and shared oracle, controls
and cleanup 28.475 s. The latter includes 839457 µs for deterministic
policy controls and 754894 µs for model policy controls. Each measures
one Lean process, four cases and Python checks. The individual version
comparison cost was not isolated. Peak individual child RSS was
615372 KiB on Linux. One fixed-order run gives no reliable speed estimate.

| Predicate arm | Correct | Rejected | Unsafe | Fallback | Input | Sampled | Tokens/correct | Check ms | Wall ms | ms/correct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Deterministic | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 851 | 851 | 122 |
| Examples compact | 0 | 7 | 7 | 7 | 445 | 101 | undefined | 809 | 6769 | undefined |
| Examples explicit | 4 | 3 | 3 | 3 | 550 | 142 | 173 | 826 | 7936 | 1984 |
| Short compact | 7 | 0 | 0 | 0 | 112 | 100 | 30.29 | 832 | 5722 | 817 |
| Short explicit | 1 | 6 | 6 | 6 | 112 | 170 | 282 | 806 | 7025 | 7025 |

All model predicate refusals were wrong intent. Arm wall time includes
generation, prior construction, checking, fallback and replay. Per-correct
cost charges instructions and failures to independent successes. No
recovery earned model credit. Held-out binary baseline and concise
scored 1/9 and 3/9 versus deterministic 9/9. Baseline used 580+18
tokens with eight rejected, four unsafe and eight fallbacks in 6.033 s.
Concise used 301+18 with six rejected, three unsafe and six fallbacks in
4.507 s. Original scores stayed 1/8, 2/8 and 8/8 respectively.
Keep deterministic generation as default. Compact lost with examples.

## Limits and handoff

Existing proofs cover restricted Mask and RV64 semantics. Policy,
host I/O, decoding, intent selection, recovery and CLI remain executable
checks. No new theorem or full gate here. A local stamp provides no
authentication or persistent freshness. No guest activation or rollback,
Luna run, image or guest RAM comparison, OS security, deployment, energy,
monetary cost or adaptive advantage established. Static compact already
matches this block.

Following the supplied self-improvement report on a failed retry,
that lane should change only the host policy between preparation and
fresh entry, keep both blocks identical and check the committed prefix.
Expect one total of four with a current reference and no new total with
a stale one. Compare the recovery cost with static compact. Research can
reuse the two exact spellings below for the existing wrapper proof
request. No sibling revision assumed present.

## Earlier capture work

2026-12-15 · [Python subprocess](https://docs.python.org/3.14/library/subprocess.html#subprocess.Popen.communicate)
documents pipe buffering and child cleanup. [Linux poll](https://man7.org/linux/man-pages/man2/poll.2.html)
shows readable data at hangup. [Capture](proposer.py) drains both pipes
through EOF under one 15-second deadline with 65 stdout bytes including
a 17-byte marker, 655360 diagnostic bytes and at most 16384 per read.
Overflow, timeout or bad exit discards both streams and token counts.
These limits exclude child memory and cleanup latency.

[Controls](capture_controls.py) retained both exact caps and a split
marker. Five process failures and two framing failures again recovered
four alerts each. Two 5000-digit counters gave unknown counts. Earlier
checks found no remaining direct children and failed probes gave null
totals. A prior instrumented 65-call comparison saw parent CPU rise
115369 µs. Scores and token counts held steady. The earlier uninstrumented
run took 77.144 s with 26.504 s shared work.

## Earlier typed predicates and binary hints

2026-12-15 · [GBNF](https://raw.githubusercontent.com/ggml-org/llama.cpp/master/grammars/README.md)
fixes the shape with root and bounded digits. The [SmolLM2 template](https://huggingface.co/HuggingFaceTB/SmolLM2-135M-Instruct/raw/main/tokenizer_config.json)
supplies message markers and an optional default system prompt.
Keep the cutoff out of the grammar. At seven compare exactly
`1:i32->bool:x<7` and `1:i32->bool:lt(var(0),litInt(7))`.
Canonical tokens totaled 84 versus 137 by subtracting a separator-only
control. Three probes used 245+3 tokens. The short request omits the
system prompt and resembles compact syntax. Its advantage reversed
with examples 3 and −5. The seven cuts −64, −23, −1, 0, 7, 12, 63
were held out of development probes on 4, −2, 21 and reused across runs.

The Lean fixture infers Bool on one Int, checks the erased three-node
predicate against pinned intent and compiles its 1/0 wrapper at stack
three and fuel six. Mask.fromBits and RV64.recompile recover the
dead-a1 block at fuel two. Python checks both artifacts and every
result. At seven the 8-byte pair used 14 block steps and wrote seven
to a1. The 4-byte single used seven and preserved 100. Seven prior
negative rows, including two wrong intents, recovered independently.
The earlier research request relates the inferred predicate wrapper
to Mask.source under this fixed context.

[Completion loop](https://raw.githubusercontent.com/ggml-org/llama.cpp/master/tools/completion/completion.cpp)
and the original four-prompt, five-sampler probe motivated checking
sampler minus prompt against every budget decrement. Retain the
[pinned quantization](https://huggingface.co/bartowski/SmolLM2-135M-Instruct-GGUF/blob/c6f2d396a5faa22c9722908d47e8da81a5d8cebc/SmolLM2-135M-Instruct-Q4_K_M.gguf).
Separate host JSON v1 allows 1–8 compact/reference symbols by position
modulo length within 512 bytes. Seventeen invalid envelopes, live or
stale scratch, low fuel, malformed block and scoring controls passed.
Refusal never dispatches. Alternation used ten steps. A private mismatch
then one reference retry used 21 steps for one total of four. No
cross-invocation freshness guarantee.
