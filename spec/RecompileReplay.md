# 2026-12-15 · Synthetic review replay v1

**Question.** Can a reviewer receive only new headers, recover an earlier
Wasm fixture after an edit and reproduce both admission and refusal?
**Hypothesis.** Splitting any delivered history at a review boundary preserves
full replay. Selective detail should reduce total JSON bytes over the seven
rounds below, even if it costs more on an initial request.

## Evidence and design

- [CloudEvents 1.0.2, id and source](https://github.com/cloudevents/spec/blob/v1.0.2/cloudevents/spec.md#id)
  scopes identity by producer and permits repeated delivery. Use origin,
  item and immutable revision as the synthetic identity. Require equality
  of the entire event on retry because a colliding ID could hide a changed
  fixture.
- [CouchDB 3.5, changes feed](https://docs.couchdb.org/en/stable/api/database/changes.html)
  guarantees only the latest change per document. A latest-state cache could
  lose an intermediate refusal. Keep every delivered revision, in first
  arrival order. No inference of source chronology.
- [EventBridge, deduplication at publish time](https://docs.aws.amazon.com/eventbridge/latest/userguide/eb-custom-bus-ordering.html)
  checked 2026-12-15. Content matching covers data and customer metadata,
  with a five-minute suppression window. Preserve metadata but use structural
  equality over the retained archive. A window would allow a late retry
  to look new.

## Contract

Start with an empty immutable archive. Freeze each finite batch, then
process later arrivals separately. Keep original input available. On an
explicitly unclear event or a conflicting key, return none, retain the old
checkpoint and escalate the entire batch with history. No automatic retry
past uncertainty. Headers include origin, item, revision, status, synthetic
head and VM fuel. Original context and exact bytes stay addressable by
header. Missing detail fails closed. Correct classification, complete
delivery, retention and atomic checkpoint publication are assumptions.
The input is typed synthetic data. There is no live feed, access change,
deployment, or guarantee about omitted upstream revisions.

In AxiomProofs.Recompile.Review, scan_spec proves prefix extension,
unique keys and exact membership. scan_append and delta_append cover
late edits. recover_delta proves ordered reconstruction even from a
later archive. delta_cost fixes **U = L = number of new records** for
lists of headers decoded by recover. The decoder requires exactly one
matching header per record. Other compression schemes and byte minima
remain open. Storage grows with distinct events. Linear searches per
item can give quadratic work. No retention policy is certified.

probe_exact preserves the local Wasm recompiler's full option result.
probe_sound links success to signed execution, intermediate stack limits,
unobserved steps, permission and two fewer VM fuel units per folded add.
The caller provides the policy. All earlier Wasm restrictions still apply.

## Results

Lean 4.36.0 checked all 6⁴ four-delivery histories at five cuts against
a pairwise conflict check and first-index oracle. All 6,480 passed.
Controls include same-key changes to context or bytes, out-of-order
revisions, changed lookup fields, missing detail and denied replacement.

Node v26.13.1 independently replayed a separate seven-round fixture,
checked every record and compared Wasm bytes before execution. All three
open fixtures returned 63. With three slots and cap 63, (63 + 1) + −1
peaks at 64 and fails. The edit 63 + (1 + −1) succeeds at fuel five,
emitting 34 bytes from 40 with fuel one. Fuel four fails. A latest-only
view would lose both the earlier refusal and acceptance by round five.

| UTF-8 JSON bytes | Full archive | Open PR detail | All new detail |
| --- | ---: | ---: | ---: |
| Cold | 157 | 215 | 215 |
| Mid-review edit and retries | 377 | 249 | 339 |
| Empty | 377 | 2 | 2 |
| Retries only | 377 | 2 | 2 |
| Note edit and short fuel | 602 | 245 | 344 |
| Merged and closed | 798 | 65 | 321 |
| Ambiguous, full fallback | 854 | 854 | 854 |
| Total | 3542 | 1632 | 2077 |

Count compact JSON arrays, each detail request header and each full
response, excluding framing, instrumentation and common evaluation output.
The first request costs 58 extra bytes. No token, latency, energy or
human quality inference follows. For identical seven-round reuses with
fixed overhead D and per-trace overhead M in byte equivalents, strict
break-even needs more than D/(1910 − M) reuses if M < 1910. Both costs
and the future workload are unknown. Keep this offline. Next test bounded
retention with explicit failure on an unavailable revision.

## Independent trace check

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileReplay
lake env lean -DwarningAsError=true tests/RecompileReplay.lean
set -o pipefail
lake env lean -DwarningAsError=true --run tests/RecompileReplay.lean | \
  node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileReplay.md | sed '1d;$d')"
```

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rounds = readFileSync(0,'utf8').trim().split('\n').map(s => JSON.parse(s));
const bytes = x => Buffer.byteLength(JSON.stringify(x));
const history = new Map(), costs = [], results = [];
const envelope = [0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,2,1,0,7,5,1,1,102,0,0,10];
function execute(actual, ops) {
  assert.deepEqual(actual, [...envelope,ops.length+4,1,ops.length+2,0,...ops,11]);
  const m = new WebAssembly.Module(Uint8Array.from(actual));
  assert.equal(new WebAssembly.Instance(m).exports.f(), 63);
}
for (const [batch, report] of rounds) {
  const next = new Map(history), fresh = [];
  let ambiguous = false;
  for (const event of batch) {
    const h = event[0], k = JSON.stringify(h.slice(0,3));
    if (h[3] === 'unclear' || (next.has(k) &&
        JSON.stringify(next.get(k)) !== JSON.stringify(event))) ambiguous = true;
    if (!next.has(k)) fresh.push(event);
    next.set(k,event);
  }
  if (ambiguous) {
    assert.equal(report,null);
    const n = bytes([...history.values(), ...batch]);
    costs.push([n,n,n]);
    continue;
  }
  const [archive, changes] = report;
  assert.deepEqual(archive, [...next.values()]);
  assert.deepEqual(changes.map(([h,e]) => [h,e]), fresh.map(e => [e[0],e]));
  const headers = changes.map(([h]) => h);
  let demand = bytes(headers), all = demand;
  for (const [h,e,out] of changes) {
    history.set(JSON.stringify(h.slice(0,3)), e);
    const fetch = bytes(h) + bytes(e);
    all += fetch;
    if (h[3] !== 'open') continue;
    demand += fetch;
    const left = h[2] === 1;
    execute(e[2], left ? [65,63,65,1,106,65,127,106] : [65,63,65,1,65,127,106,106]);
    const fits = !left && h[5] >= 5;
    assert.equal(out !== null, fits);
    if (fits) {
      assert.equal(out[1],1);
      execute(out[0],[65,63]);
    }
    results.push(fits);
  }
  costs.push([bytes(archive), demand, all]);
}
assert.deepEqual(results,[false,true,false]);
assert.equal(history.size,7);
assert.equal(rounds.length,7);
console.log(costs, [0,1,2].map(i => costs.reduce((s,c) => s+c[i],0)));
```
