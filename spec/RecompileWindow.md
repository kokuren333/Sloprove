# 2026-12-15 · Review with a bounded detail window

**Question.** How many recent records suffice for exact review without a full
reload? Can a two-record window preserve the full report and reduce total
JSON bytes on a separate trace including unavailable detail? Predict exact
agreement and fewer bytes overall, with losses on misses.

## Evidence and choice

- [etcd 3.6 watch guarantees](https://etcd.io/docs/v3.6/learning/api_guarantees/#watch-apis)
  tie reliable resumption to retained history. Model the cutoff explicitly.
  Local delivery order supplies the index. Item revisions need not be dense.
- [Microsoft Graph delta overview](https://learn.microsoft.com/en-us/graph/delta-query-overview)
  describes retries, restart on 410 and initial latest-state summaries.
  Adopt resynchronization on expiry. Reject reconstructing old decisions
  from latest state since equal heads can have different budgets.
- [Interaction cost study, 2026-08-17](https://arxiv.org/abs/2608.16370)
  reports retrieval increases with similar completion in one environment
  and no corresponding surge in another. Checked the abstract. Count
  repeated requests and responses alongside correctness. No extrapolation
  from agent scores.

## Contract and proof

Start empty. Keep the original batch and immutable sender archive, including
context and owned bytes. Use v1 scan and ordered new headers. Request each
new open PR plus explicit historical lookups in order, including repeats.
Try the last two records, then on miss discard partial detail and request the
whole frozen archive once. Missing full detail, conflicting retries and
ambiguity stop publication for human review. Retain failed input externally
until resolved. A refused replacement is a completed decision.

For arbitrary valid archives and available requests, Window.recent_iff and
minimum give **L = U** in suffix records, counting from the oldest requested
record through the end, zero for no requests. No capacity fixes absence.
Window.review_eq proves identical optional reports for every capacity.
rollback and retry show how a missing revision leaves the checkpoint
unchanged and resubmission with later arrivals recovers both deltas.
Assume atomic publication and faithful retention. The model cannot detect
undelivered updates without a request. Only the fast lookup view is bounded.
The full archive grows, deriving a suffix traverses it and lookups are
linear per request. No host memory bound, live watcher or policy change.

## Held-out trace and cost

Lean 4.36.0 tested 84 capacities across 11 successful scans, from zero
through archive length plus one. The evaluation events are separate from
development controls. Node v26.13.1 checked all 13 reports and checkpoints
against pairwise conflict detection and first occurrences. Ten records
survived. Four reloads include a missing note that blocked publication
until resubmission. A context collision and an unclear status also stopped
publication. Empty and duplicate-only batches preserved the checkpoint.

Across nine open requests including repeats, four replacements passed.
The oracle checked exact modules, engine execution, signed operand peaks,
depth and translated fuel. Both associations return −64. The left reaches
−65 and fails magnitude 64. The right fits three slots but needs five
steps. Truncation fails. A sum of 64 requires a two-byte signed immediate.
Use the original Wasm subset with permission and unobserved steps. Engine
fuel and timing are outside the proof.

| Compact UTF-8 JSON per trace | Full | Two records |
|---|---:|---:|
| Extra requests and final reports | 2357 | 2357 |
| Other traffic | 8401 | 5558 |
| Total bytes | 10758 | 7915 |
| Messages | 39 | 63 |

Both send the archive on full replay or raw history plus batch on conflict.
Compact otherwise sends headers, any detail request and response, and on
miss a full request and response. Count each task input and output even
when empty. Exclude common ingestion, instrumentation and framing. The cold
round costs 52 extra bytes and all four reloads lose. Removing just the
two empty no-request rounds cuts savings from 2843 to 1451 bytes.

With f framing bytes per message, M additional bytes per trace and D fixed
bytes, strict break-even requires more than D/(2843 − 24f − M) identical
reuses for positive denominator. Illustratively D=10000, M=0 and f=64
require eight. At f=119 even zero overhead elsewhere loses. Actual tokens,
quality beyond this task, latency, energy and lifetime costs including
discovery, migration, verification, maintenance and rollback are unknown.
Keep offline pending representative measurements. Next test an exact
synthetic neural merge against finite precision.

## Independent replay

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileWindow
lake env lean -DwarningAsError=true tests/RecompileWindow.lean
set -o pipefail
lake env lean -DwarningAsError=true --run tests/RecompileWindow.lean | \
  node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWindow.md | sed '1d;$d')"
```

```js
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const rows = readFileSync(0,'utf8').trim().split('\n').map(x => JSON.parse(x));
const json = JSON.stringify, bytes = x => Buffer.byteLength(json(x));
const key = e => json(e[0].slice(0,3));
const prefix = [0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,2,1,0,7,5,1,1,102,0,0,10];
const frame = ops => [...prefix,ops.length+4,1,ops.length+2,0,...ops,11];
const run = b => new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(b))).exports.f();
let yes=0, no=0, hits=0, misses=0, stops=0, history=[];
function judge([h,,b]) {
  if (h[3]!=='open') return 'context';
  if (h[4]==='cc') {
    assert.deepEqual(b,[0,97,115,109]);
    assert.equal(WebAssembly.validate(Uint8Array.from(b)),false);
    no++;
    return null;
  }
  const ops = {aa:[65,64,65,127,106,65,1,106], bb:[65,64,65,127,65,1,106,106],
               dd:[65,63,65,1,106]}[h[4]];
  assert.deepEqual(b,frame(ops));
  const v=run(b), stack=[];
  let steps=0, peak=0, depth=0;
  for(let i=0;i<ops.length;steps++) {
    if(ops[i++]===65) stack.push(ops[i++]<<25>>25);
    else stack.push(stack.pop()+stack.pop());
    depth=Math.max(depth,stack.length);
    peak=Math.max(peak,Math.abs(stack.at(-1)));
  }
  assert.deepEqual(stack,[v]);
  if(peak>64 || depth>3 || steps>h[5]) {no++; return null}
  const out=frame(v===64?[65,192,0]:[65,64]);
  assert.equal(run(out),v);
  yes++;
  return [out,h[5]-steps+1];
}
const totals=[0,0,0,0], counts=[0,0];
for(const [batch,extra,window,report,saved] of rows) {
  const raw=history.concat(batch);
  const conflict=raw.some(e=>e[0][3]==='unclear' ||
    raw.some(f=>key(f)===key(e) && json(f)!==json(e)));
  const next=raw.filter((e,i)=>raw.findIndex(f=>key(f)===key(e))===i);
  const delta=next.slice(history.length).map(e=>e[0]);
  const req=delta.filter(h=>h[3]==='open').concat(extra);
  const idx=req.map(h=>next.findIndex(e=>json(e[0])===json(h)));
  const full=conflict?raw:next;
  const wire=conflict?[raw]:[delta];
  let expected=null;
  if(conflict) {assert.equal(window,null); stops++}
  else {
    const need=Math.max(0,...idx.filter(i=>i>=0).map(i=>next.length-i));
    const hit=!idx.includes(-1) && need<=2;
    assert.deepEqual(window,[need,hit]);
    if(req.length) wire.push(req,hit?idx.map(i=>next[i]):null);
    if(!hit) {misses++; wire.push(['full'],next)}
    else hits++;
    if(!idx.includes(-1)) {
      expected=[delta,idx.map(i=>[next[i],judge(next[i])])];
      history=next;
    } else stops++;
  }
  assert.deepEqual(report,expected);
  assert.deepEqual(saved,history);
  const common=bytes(extra)+bytes(expected);
  const costs=[bytes(full)+common,wire.reduce((n,x)=>n+bytes(x),common),bytes(extra),bytes(expected)];
  counts[0]+=3;
  counts[1]+=2+wire.length;
  costs.forEach((x,i)=>totals[i]+=x);
  console.log(costs.slice(0,2),window);
}
assert.equal(rows.length,13);
assert.deepEqual([yes,no,hits,misses,stops,history.length],[4,5,7,4,3,10]);
assert.deepEqual(totals,[10758,7915,213,2144]);
assert.deepEqual(counts,[39,63]);
console.log({totals,counts,yes,no,hits,misses,stops,records:history.length});
```
