# Check compact typed predicates against fixed intent and replay RV64

2026-12-15 · Reviewed the preliminary literature comparison, pinned
runtime, [research](../spec/RecompileResearch.md) and
[block contract](../spec/RecompileRV64.md). Independently checked both
primary sources before editing.

- [llama.cpp GBNF guide](https://raw.githubusercontent.com/ggml-org/llama.cpp/master/grammars/README.md)
  specifies the whole output with `root`, inclusive `{m,n}` repetition
  and `--grammar` on llama-completion. Local build 017c3a7 accepted a
  fixed type and operator with an optional minus and at most ten digits.
  Keep the same literal rule across arms. Reject fixing the requested
  number in the grammar because that would hide wrong intent.
- [SmolLM2 135M Instruct tokenizer configuration](https://huggingface.co/HuggingFaceTB/SmolLM2-135M-Instruct/raw/main/tokenizer_config.json)
  defines special tokens 1 and 2 for message start and end. Its template
  supplies a default system message if absent and appends the assistant
  prefix for generation. This determines prompt overhead, while GBNF
  restricts sampling. Use explicit message markers in raw completion
  mode, including the assistant prefix. The short arm deliberately omits
  the default system message. Count local GGUF tokens for both formats.
  Neither source predicts whether the model will copy the cutoff.

## Reproduce offline

Run from the repository root with Python 3.11+ and Lean 4.36.0 on PATH.
The optional second command requires the installed LLAMA_COMPLETION
and SLOP_TINY_MODEL files. Both commands passed.

```sh
python3 -B ai-harness/smoke.py
python3 -B ai-harness/smoke.py --model
```

[Coverage and limits](coverage.json) pin the model SHA256 and cases.
The launcher takes no external source. It prints aggregate JSON and
cleans its temporary Lean imports. Two Lean threads, 60 seconds per
call and 120 total. SmolLM2-135M-Instruct Q4_K_M uses CPU only, two
generation and two batch threads, context 512, seed 42, temperature
zero, 15 seconds per process, at most 48 predictions per predicate,
two per binary hint and one per tokenizer probe. No model retries or
repairs. No network or model required for deterministic replay.

## One signed stream

[Predicate proposals](predicate.py) use exactly `1:i32->bool:x<7` or
`1:i32->bool:lt(var(0),litInt(7))` at seven. Require the completion
build's exact end marker, then 1–48 printable ASCII bytes per row.
No whitespace trimming, model code, free nesting or effects. The
host JSON plan v1 and guest formats are separate and unchanged.

[Lean fixture](Predicate.lean) takes seven bounded rows on stdin.
It round-trips the canonical signed i32 literal, constructs three
Raw nodes and calls `infer [.int]` and `expect .bool`. It checks the
erased predicate against the independently pinned intent before
compiling the 1/0 conditional. Limit the cutoff to Mask's −64…63
before unary encoding. Check stack 3, fuel 6, lift the encoded program
with `Mask.fromBits`, emit the pair and call `RV64.recompile` with
dead a1 and fuel 2. Rebuild from versioned text and compare both
artifacts before running the encoded VM and both RV64 blocks.
Python independently reconstructs the bytes and every comparison.

At seven, the short compact model output passed without fallback.
For −2147483648, −1, 0, 6, 7, 8, 2147483647 the results were
1, 1, 1, 1, 0, 0, 0. Four alerts. The 8-byte pair used 14 block
steps and wrote 7 to a1. The static 4-byte single used 7 steps and
preserved 100. These costs exclude host checking and dispatch.

Both deterministic formats passed all seven cutoffs. All seven negative
rows retained the separately prepared explicit artifact for their own
intent and replayed it once. These included 8 for 7, −63 for −64
(identical sampled bits), stale version, unsigned type, effect syntax,
trailing data and leading zero. Checks also rejected invalid framing,
oversize, wrong operand type, i32 and Mask overflow, changed bytes,
changed text and reuse under another intent. No rejected proposal ran.

## Paired measurements

Same cutoffs −64, −23, −1, 0, 7, 12, 63 and stream throughout. The
examples arm demonstrates 3 and −5. After its first run, a development
screen on 4, −2, 21 compared raw continuation, a direct comparison and
a prose request. Exact compact/explicit text matches were 0/3 and 3/3,
3/3 and 0/3, then 0/3 and 0/3 respectively. These were syntax probes
outside scoring. Keep the original arms and add the same short request
`Return the predicate x<k` with the decimal cutoff substituted for both
formats. The seven cases were held out of examples and development
probes, but reused across rounds. The short request resembles compact
syntax. This measures constrained literal transfer on fixed cases.

| Arm | Correct | Rejected | Unsafe | Fallback | Input | Sampled | Tokens/correct | Check ms | Wall ms | ms/correct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Deterministic | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 783 | 783 | 112 |
| Examples compact | 0 | 7 | 7 | 7 | 445 | 101 | undefined | 780 | 6756 | undefined |
| Examples explicit | 4 | 3 | 3 | 3 | 550 | 142 | 173 | 729 | 7305 | 1826 |
| Short compact | 7 | 0 | 0 | 0 | 112 | 100 | 30.29 | 765 | 5570 | 796 |
| Short explicit | 1 | 6 | 6 | 6 | 112 | 170 | 282 | 782 | 6714 | 6714 |

Every predicate rejection was an unsafe wrong intent. Zero malformed
answers or process errors. Correct counts exclude recovered answers.
Wall sums generation including startup and diagnostics, plus batch
checking, prior construction, dispatch, fallback and replay. Per-correct
cost divides the whole arm including failures by independent successes.
The original two arms repeated their first scores and token counts.

Canonical source alone took 84 compact versus 137 explicit tokens
across seven tasks. Three separate one-sample probes used eight
message-start separators per prompt, subtracting the empty control
from each nonempty prompt. A final message-end separator had stopped
the executable before prompt evaluation and yielded unusable counts.
The final probes consumed 245 input and 3 sampled tokens in 2.144 s.
Generation counts include instructions and sampled stops. The harness
requires sampler minus prompt counts to agree with every budget
decrement, otherwise sampled totals are null.

Final paired run including binary hints and probes took 69.342 s inside
main, with 18.765 s shared oracle, controls and cleanup, 0.425 s model
preflight and 606368 KiB peak individual child RSS on Linux. Fixed
order and cache effects limit timing comparisons. No guest RAM, image,
energy or monetary measurements. Keep deterministic generation as
default. The compact result reversed with prompt style and the static
single already matches the selected block.

## Scope and handoff

Existing proofs cover restricted Mask and RV64 semantics. Decoding,
intent selection, the fixture, recovery, CLI and costs are executable
observations. No new theorem, full gate, Luna run, QEMU boot, persistent
activation, OS security or adaptive advantage claimed. Next, research
can check a lemma relating the inferred three-node Bool predicate
under the pinned context to `Mask.source` after wrapping with 1/0.
Self-improvement can independently recheck the seven fixture's source
and bytes, veto a changed threshold or live a1 before activation and
compare recovery with static compact. No sibling changes assumed.

## Earlier binary hints

2026-12-15 · [Completion loop](https://raw.githubusercontent.com/ggml-org/llama.cpp/master/tools/completion/completion.cpp)
accepts prompt and sampled tokens into the sampler. The original local
probe gave four input and five sampler tokens for one prediction.
[SmolLM2 model card](https://huggingface.co/HuggingFaceTB/SmolLM2-135M-Instruct)
reports 29.9 IFEval, a different task. Retained the raw digit comparison
and [pinned quantization](https://huggingface.co/bartowski/SmolLM2-135M-Instruct-GGUF/blob/c6f2d396a5faa22c9722908d47e8da81a5d8cebc/SmolLM2-135M-Instruct-Q4_K_M.gguf).

The paired rerun reproduced original deterministic/baseline/concise
scores 8/1/2 of 8 and held-out 9/1/3 of 9. Held-out baseline used
580+18 tokens with four unsafe and eight fallbacks. Concise used
301+18 with three unsafe and six fallbacks. Refusal never dispatches.
V1 allows 1–8 compact/reference symbols by position modulo length
within 512 bytes. Seventeen invalid envelopes, live or stale scratch,
low fuel, malformed bytes and score controls passed. Alternation took
10 steps. A forced private mismatch and one reference retry took 21
steps with one total of four. No cross-invocation freshness guarantee.
