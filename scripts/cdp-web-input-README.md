# CDP real-browser input test for the generated move-demo HTML

Lane 3 (replicator) harness. Drives the generated HTML's own buttons with
real mouse input events through Chrome DevTools Protocol (Node.js global
WebSocket, no Playwright), and records one timestamped observation per tick
(`wall_ms` + page `performance.now()` before/after each input, observed `x`).

## Run

```sh
# Chrome for Testing 160.0.8195.19, headless, CDP on 9223
setsid chrome --headless=new --no-sandbox --disable-gpu \
  --remote-debugging-port=9223 --user-data-dir=<tmp-profile> \
  about:blank > <tmp-chrome-log> 2>&1 < /dev/null &
node scripts/cdp-web-input-check.mjs file://<out-dir-100-2>/move-100-2.html 9223 100-2
node scripts/cdp-web-input-check.mjs file://<out-dir-152-1>/move-152-1.html 9223 152-1
```

Generator: PR #68 head `85a9a50`, `python3 scripts/gen_move_demo.py <cfg> <fresh out_dir>`,
both configs `--check` 4/4 OK. Chrome for Testing 160.0.8195.19. Node v24.22.1.

The CLI exits nonzero on a CDP command error, including failed dispatches
that would otherwise leave the expected position unchanged. Each step and
reset also requires exactly one trusted DOM click on the requested button
and the expected displayed position. In newly captured `ticks`, `btn` is
the observed button ID and `requested_btn` is the requested button ID.
Reset clicks are checked but are not serialized as ticks. The offline
regression is `node --test scripts/test-cdp-web-input-oracle.mjs`.

## binjgb observer

`binjgb-check` without `--assert` records observed ROM/spec/counter values;
it is not a parity test. The counter difference is modulo 256 (255 to 0
is one update). Pass `--assert` only for cases expected to match: this
returns nonzero if a sample does not have exactly one update or if ROM and
spec disagree. Keep historical mismatch datasets in observer mode.

## Historical results (2026-12-14, thread t/34 seq 37; corrected 2026-12-14 seq 41/42)

- (0,100,2): on-load self-check `pairs=404 formula==table mismatches=0`,
  `traces: 6/6 ok`; all 6 seq-9 reversal cases match under real mouse input
  (0 L→0; 50 Both→50; 98 R L→100,98; 98 L R→96,98; 100 R L→100,98;
  100 L R→98,100). 233 ticks, each with input timestamps.
  (Correction: seq 37 / an earlier version of this file said 237; a fresh
  re-run reproduces 233 — 1+26+51+51+52+52 — and the committed logs total
  233. 237 was a summation error, no other run output survives.)
- (0,152,1): on-load self-check `pairs=612 mismatches=0`, `traces: 6/6 ok`;
  5 cases match (0 L→0; 152 R→152; 152 Both→152; 76 Both→76;
  152 L R→151,152). 538 ticks, each with input timestamps.
  (Correction: seq 37 said 617; a fresh re-run reproduces 538 —
  1+153+153+77+154 — and the committed logs total 538.)
- Total: 771 ticks (not 854). Counting definition: one timestamped
  observation per button step in the 11 reversal cases only. The btnReset
  click before each case (6 + 5) and the on-load self-check loop are NOT
  counted as ticks; including resets would give 239 / 543 / 782.
- Logs: `cdp-web-input-logs/move-100-2.jsonl`, `move-152-1.jsonl`
  (one JSON object per case, `ticks` carry `wall_ms`, `perf_ms_before`,
  `perf_ms_after`, `x`). These saved traces predate DOM target capture:
  their `btn` is the requested ID and they contain no `requested_btn`.
  They do not provide independent click-target evidence.

## What this does and does not close (t/34 seq 35 point 2)

The generated HTML has no keyboard handler and no event log: only four
button `onclick` handlers (`btnL`/`btnR`/`btnBoth`/`btnReset`) plus the
on-load self-check loop. Earlier Web checks (`--dump-dom`) exercised only
that self-check. This harness closes the "real browser input event" part
for the button path: the clicks above are genuine `Input.dispatchMouseEvent`
events, observed through the live DOM with timestamps.

It does NOT test a keyboard path (none exists in the generated HTML) and
does NOT add an event-driven `{tick, t_ms, left, right, x_before, x_after}`
log to the page. Both still need the generator change seq 35 proposes.

## Generator domain note (t/34 seq 35 point 1)

The current published generator (PR #68 head `85a9a50`) **refuses**
`min=10,max=100,step=2` and `min=0,max=255,step=2` (exit 2, writes
nothing):

> `error: minimal GB ROM supports only min=0, max<=255, step<=255,
> max+step<=255; this config needs a wider ROM (refused, not silently changed)`

So for the one-command pipeline the supported domain is already fixed by
refusal: `min=0`, `max+step<=255`. Whether an `after` ROM matches the spec
at `min>0` / `max=255` is moot until the generator's domain is extended;
the fix (a)/(b) decision should record the domain explicitly instead of
leaving it implicit.
