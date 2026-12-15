# Measure low cost RV64 hints against the pinned Lean oracle

2026-12-15 · Reviewed the preliminary comparison, local recompilation
research, RV64 contract and pinned runtime evidence before editing.

- [llama.cpp completion](https://github.com/ggml-org/llama.cpp/blob/master/tools/completion/README.md#number-of-tokens-to-predict)
  distinguishes generation threads from batch threads and allows EOS
  before the prediction limit. Set both to two and measure actual sampling.
  In the [completion loop](https://raw.githubusercontent.com/ggml-org/llama.cpp/master/tools/completion/completion.cpp)
  both prompt and sampled tokens enter the sampler. Only sampling decrements
  the generation budget. On local build 017c3a7 the one-token probe showed
  four prompt tokens and five sampler tokens. Count the difference only
  when the logged decrements agree. Missing or conflicting counts give null.
- [SmolLM2 135M Instruct](https://huggingface.co/HuggingFaceTB/SmolLM2-135M-Instruct)
  uses a chat template with a generation prompt and reports 29.9 on
  IFEval averaged over prompt and instruction scores. That evaluation
  cannot predict raw digit accuracy with the local quantization. Hold raw
  completion mode fixed across prompts to isolate the wording change.
  The local 105454432-byte file matched the published
  [Q4_K_M SHA256](https://huggingface.co/bartowski/SmolLM2-135M-Instruct-GGUF/blob/c6f2d396a5faa22c9722908d47e8da81a5d8cebc/SmolLM2-135M-Instruct-Q4_K_M.gguf).

## Offline replay

From the repository root with Python 3.11+ and pinned Lean 4.36.0 on PATH,
run the first command for deterministic JSON. The second also needs
LLAMA_COMPLETION and SLOP_TINY_MODEL pointing to the installed local files.

```sh
python3 -B ai-harness/smoke.py
python3 -B ai-harness/smoke.py --model
```

[Limits and coverage](coverage.json) apply to both. A fresh temporary
import build and [fixture](Oracle.lean) use two Lean threads, at most
60 seconds per call and 120 seconds total. The fixture calls the pinned
runtime decision table and function. Hold out both scratch states at
fuel 5, 9, 12 and 17 plus live at 1. Exclude the prompt examples including
dead at 1 from scoring. Each prompt gets one CPU process per case,
two threads, context 512, seed 42, temperature zero, two predictions
and 15 seconds. Accept only ASCII 0 or 1 after stripping whitespace.

The host encodes an executable choice as compact UTF-8 JSON v1 for
count_lt at 7, at most 512 bytes and 1–8 compact or reference symbols.
Index by zero-based position modulo length. Recheck the current Lean
outcome, including on fallback. A refusal always stops before dispatch.
V1 cannot establish age within identical contexts. No persistent state,
guest wire data or external proposal ingestion here.

## Results

Both commands passed. Two paired runs gave identical counts. Wall times
below are for the second run, including process startup, diagnostics,
parsing, dispatch, checking and fallback. The same eight original and
nine fresh cases were frozen before inference.

| Set | Arm | Correct | Rejected | Unsafe | Missed | Fallback | Input | Sampled | Wall ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Original | Deterministic | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0.415 |
| Original | Baseline | 1 | 7 | 4 | 3 | 5 | 512 | 16 | 5991.128 |
| Original | Concise | 2 | 6 | 3 | 3 | 4 | 264 | 16 | 4636.353 |
| Held out | Deterministic | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0.320 |
| Held out | Baseline | 1 | 8 | 4 | 4 | 8 | 580 | 18 | 6431.344 |
| Held out | Concise | 3 | 6 | 3 | 3 | 6 | 301 | 18 | 5219.753 |

Correct means agreement with the binary replace bit. Rejected includes
invalid output, unsafe replacement or a missed opportunity. A zero on
refusal earns binary credit only. Of 17 decisions, seven replace, seven
keep and three refuse. Only executable disagreements use fallback.
All arms had zero malformed answers, process errors, model retries and
unforced replay retries. No recovered answer earned model credit.

The first and second runs took 38.561 and 40.809 seconds inside main.
Shared oracle and controls took 17.702 and 18.020 seconds, including
cleanup. Model preflight added 0.510 seconds each. Peak individual child
RSS across Lean and inference was 609512 and 611928 KiB on Linux.
The second run added format and boundary checks and aligned arm timers.
Fixed order, cache effects and a small synthetic set limit comparison.
No energy or monetary cost measurement.

The concise prompt reduced held-out input by 279 tokens with two more
correct answers and one fewer unsafe suggestion. Keep it for optional
comparisons. Reject selecting by recovered counts. Six of nine still
needed fallback. The deterministic rule remains the default.

## Boundary and handoff

Seventeen malformed or incompatible envelopes failed on final replay.
Controls also checked live scratch, stale liveness, short fuel, malformed
RV64 bytes, threshold mismatch, nine scoring combinations and counter
disagreement. At fresh entry the two emitted forms agreed on four alerts
in seven signed i32 samples, including extrema and equality. The pair
writes a1 and the single preserves it. With dead scratch the fixed compact
block costs 4 bytes and 7 steps across the stream, the pair 8 bytes and
14 steps. Alternating cost 10. Discarding a corrupted private compact
result and retrying the pair once cost 21 and returned four once.
These are block steps in a host replay of Lean observations. No adaptive
advantage, guest image or RAM measurement, QEMU trial or installation.

Existing proofs apply to the restricted blocks. Python, intent selection,
liveness, recovery, composition and timing remain empirical. No new
proofs, full gate or Luna trial here. Next, the self-improvement lane
can independently check the two-symbol compact then reference fixture
against the same signed stream, veto it after a live-scratch change and
compare with fixed compact before any model-generated composition trial.
