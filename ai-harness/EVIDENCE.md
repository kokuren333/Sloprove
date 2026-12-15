# Bound local model output and replay checked fallback after capture failures

2026-12-15 · Reviewed the preliminary comparison, [research](../spec/RecompileResearch.md),
[RV64 contract](../spec/RecompileRV64.md), pinned runtime and prior lane
results. Independently checked both primary sources before editing.

- [Python 3.14 subprocess, Popen.wait and communicate](https://docs.python.org/3.14/library/subprocess.html#subprocess.Popen.communicate)
  warns that waiting first can block on a full pipe. Communicate buffers
  the data in memory, and its timeout leaves killing the child to the
  caller. Use unbuffered binary pipes and explicitly kill a pending
  direct child on failure. The Popen context closes and reaps it.
- [Linux poll(2), POLLHUP and FIFO example](https://man7.org/linux/man-pages/man2/poll.2.html)
  shows two readable hangups delivering ten then six bytes before the
  final hangup. Python describes process lifetime and buffering. Linux
  explains why producer exit alone cannot finish a stream. Multiplex
  nonblocking reads and retire each descriptor only on a zero-byte read.
  This preserves a split end marker and the final diagnostic counters.

## Reproduce offline

Both commands passed on Linux with Python 3.14.4 and Lean 4.36.0.
Run from the repository root. The first requires no model. The second
uses only the installed LLAMA_COMPLETION and SLOP_TINY_MODEL files.

```sh
python3 -B ai-harness/smoke.py
python3 -B ai-harness/smoke.py --model
```

The launcher accepts no external source and prints aggregate JSON.
[Coverage](coverage.json) records the model digest, cases and budgets.
Temporary Lean imports are removed. Lean uses two threads, 60 seconds
per call and 120 total. SmolLM2-135M-Instruct Q4_K_M, completion build
017c3a7, CPU only, two generation and two batch threads, context 512,
seed 42, temperature zero. At most 48 predictions per predicate, two
per hint, one per tokenizer probe. Zero model retries or repairs.

## Collection and recovery

Before editing, the 65 real calls peaked at 51 bytes of stdout and
509678 of stderr. [The collector](proposer.py) allows 65 bytes of stdout
including the 17-byte predicate end marker, and 655360 bytes of separate
diagnostics. This leaves room for variation in verbose logs. Read up
to 16384 bytes or remaining space plus one, whichever is smaller.
Reject overflow immediately. Truncating after capture would allocate
the excess and could hide trailing data. One 15-second monotonic deadline
covers both pipes and exit. Process creation and cleanup may take longer.
The caps limit retained payload. Python allocations, kernel buffers,
child memory and descendants have no corresponding guarantee here.

Overflow, timeout or unsuccessful exit discards both streams and leaves
token totals unknown. Require one complete marker and 1–48 printable
ASCII bytes for predicates. Framing failures reject the row even with
complete counters. An unavailable tokenizer probe now reports null totals
and an incomplete trial after replay. No untrusted text runs as code.

[Smoke controls](capture_controls.py) passed at both exact limits and
with a split marker around 640 KiB of diagnostics. Five process failures
covered one extra byte on either stream, a stall before or after closing
both pipes and nonzero exit. Two more rows had a missing final byte or
trailing data. Each of the seven cases entered a separate unchanged
[Lean batch](Predicate.lean) at cutoff seven. Zero accepted, seven
fallbacks. Each rebuilt and rechecked the prior explicit artifact and
returned 1,1,1,1,0,0,0 for exactly four alerts. No recovery scored as
model success. Two 5000-digit counters yielded unknown counts.

A separate local waitpid check found no remaining child after each of
the nine fixtures. Probe runs with failed exit or inconsistent counters
reported three errors apiece and null totals. A full diagnostic buffer
of incomplete timer labels yielded no counts.

## Cost and accuracy

One before and after comparison summed process_time_ns around complete
for the 65 real calls only. Parent CPU rose from 3470612 to 3585981 µs,
an observed increase of 115369 µs or 1.77 ms per call. This includes
process launch, collection and diagnostic parsing. Wall time in main
went from 67.948 to 74.329 s, including 19.153 then 25.762 s for shared
oracle work, controls and cleanup. The second run added seven Lean
batches and two intentional timeouts. Fixed order, load and caching
prevent attributing the difference solely to collection.

The final uninstrumented model run took 77.144 s in main including
26.504 s shared oracle and controls, 0.344 s preflight and 2.175 s for
three tokenizer probes. Peak individual child RSS was 610292 KiB on
Linux. Three stream descriptor permission warnings also appeared on
a shell-only listing and disappeared with login startup disabled.
The model run exited zero with all 65 calls accounted for,
3121 input and 584 sampled tokens including probes. Both bounded runs
matched the pre-change scores and token counts on the same cases.

| Predicate arm | Correct | Rejected | Unsafe | Fallback | Input | Sampled | Tokens/correct | Check ms | Wall ms | ms/correct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Deterministic | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 764 | 764 | 109 |
| Examples compact | 0 | 7 | 7 | 7 | 445 | 101 | undefined | 797 | 6738 | undefined |
| Examples explicit | 4 | 3 | 3 | 3 | 550 | 142 | 173 | 742 | 7706 | 1926 |
| Short compact | 7 | 0 | 0 | 0 | 112 | 100 | 30.29 | 818 | 5488 | 784 |
| Short explicit | 1 | 6 | 6 | 6 | 112 | 170 | 282 | 745 | 6862 | 6862 |

All model predicate refusals were wrong intent. Wall includes startup,
generation, checking, prior construction, fallback and replay. Per-correct
cost charges failures and instructions to independent successes. Held-out
binary baseline and concise scored 1/9 and 3/9 versus deterministic 9/9.
Baseline used 580+18 tokens with eight rejected, four unsafe and eight
fallbacks in 6.163 s. Concise used 301+18 with six rejected, three
unsafe and six fallbacks in 4.866 s. Original scores stayed 1/8, 2/8
and 8/8 respectively. Keep deterministic generation as default.

## Limits and handoff

Existing proofs cover restricted Mask and RV64 semantics. Host I/O,
decoding, intent selection, recovery, CLI and measurements remain
executable checks. No new theorem, full gate, Luna run, guest boot,
RAM or image comparison, deployment, OS security, energy, monetary
cost or adaptive advantage established. Static compact already matches
the chosen block. Following the supplied self-improvement evidence,
that lane can test a lost or overlong offer before activation and
verify unchanged artifact binding, one committed total of four and
the same guest work as the static fallback. No sibling revision assumed.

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
