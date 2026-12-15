# 2026-12-15 · Minimum detail replies for offline review

**Question.** What is the smallest additive reply cost for exact review
when historical requests repeat? Predict one copy per distinct requested
header on complete snapshots, identical decisions and fewer total bytes
on repeated reads. Expect little benefit when requests are unique.

## Evidence checked 2026-12-15

- [DataLoader v2.2.3](https://raw.githubusercontent.com/graphql/dataloader/v2.2.3/README.md)
  describes request-local memoization and index-aligned responses. Keep
  the order at the receiver. Reject cross-review reuse based on head alone.
- [DynamoDB BatchGetItem](https://docs.aws.amazon.com/amazondynamodb/latest/APIReference/API_BatchGetItem.html)
  rejects repeated keys, can omit missing items and allows unordered partial
  results. Deduplicate before sending. A missing occurrence stops publication.
  Assume one frozen snapshot, stronger than default eventual reads.
- [Same Simulation, Different Evidence, October 2026, appendix D](https://arxiv.org/abs/2610.26836)
  reports lower accuracy for indexed retrieval on paired frozen outputs.
  Require identical restored evidence before judgment. This experiment
  measures deterministic checks only. Human and model quality remain open.

## Contract

Use the [v1 scan](RecompileReplay.md) with [Window demand](RecompileWindow.md).
The receiver keeps all ordered requests including repeats. Send distinct
full headers and return matching events in archive order. Recover by
header, including origin, revision, status, head and fuel. Retain originals
on scan failure or missing detail. Trust faithful transport and complete
immutable history. Header equality cannot authenticate substituted content.
No live service, permissions, external publication or automatic fallback.

Lean proves exact optional reports including checkpoints. For a valid
archive and successful full recovery, every whole-event list giving
that answer through recover must contain every selected event.
The packet contains each once. Thus L = U = sum of selected weights
for any fixed natural event weights. No prior detail at the receiver.
The cap test succeeds exactly when full recovery succeeds and such a
reply fits. A failed review preserves the old checkpoint. No minimum
for missing demand, alternative codecs or total traffic. The cap covers
response payload only. Constructing the packet can traverse the entire
archive before refusal. Storage grows with distinct events.

## Held-out results

Lean 4.36.0 checked a separate synthetic evaluation trace and its
variant tripling explicit requests in forward, reverse and forward order.
Use compact UTF-8 event JSON length plus one per record. Check exact
cap, one below when positive, and reversed delivery. Node v26.13.1
independently reconstructed every report, checkpoint and packet across
32 rounds. Each trace retained 11 records and stopped four times for
missing detail before a late edit and retry, a context collision,
ambiguity and a mismatched fuel field. Empty and retry-only rounds included.

Every open module runs to 64. Replay requires permission, unobserved steps,
two slots and magnitude 65. Reaching 66, needing three slots, four fuel
instead of five on the same head, or a padded immediate each blocks
replacement. Accepted canonical folds keep spare VM fuel plus one.
Engine execution carries no VM budget. Accepted/refused occurrences
were 7/9 and 17/19 respectively.

| Mode | Messages per trace | Single reads bytes | Tripled bytes | Median ms single / tripled |
|---|---:|---:|---:|---:|
| Full | 48 | 18288 | 24216 | 2.248 / 2.856 |
| Ordered detail | 70 | 10621 | 21319 | 2.093 / 2.834 |
| Packet | 70 | 10612 | 16540 | 2.139 / 2.817 |

Count explicit requests and final reports, full archive or delta plus
nonempty demand exchange, raw history with batch on scan failure.
Common ingestion and transport framing excluded. Ordered detail returns
null per missing item. Omitting those markers saves nine bytes on
single reads. Tripling reads reduces transmitted detail from 58 records
to 24 with packets. Time the in-process JS replay including scanning,
JSON round trips, engine checks and report assertions, rotating order,
three warmups then 21 samples per mode. Quartiles overlap. Lean, network
and model latency, actual tokens, energy and memory remain unknown.

Against ordered detail, for repeated-read trace share p, margin is
9 + 4770p − M bytes per trace after marginal overhead M. Strict
break-even exceeds D/margin reuses for positive margin, including
discovery, verification and migration in D and maintenance and rollback
in M. At illustrative D=10000, M=10, tripled reads need three traces
and single reads never pay. Against full replay subtract 22 framing
charges per trace from gross savings of 7676 bytes. Workload mix and
lifecycle costs are unknown. Keep offline. Rotate to Neural next.

## Independent replay

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompilePacket
lake env lean -DwarningAsError=true tests/RecompilePacket.lean
set -o pipefail && lake env lean -DwarningAsError=true --run tests/RecompilePacket.lean | node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompilePacket.md | sed '1d;$d')"
~~~

```js
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const rows=readFileSync(0,'utf8').trim().split('\n').map(JSON.parse)
assert.equal(rows.length,32)
const json=JSON.stringify, bytes=x=>Buffer.byteLength(json(x)), eq=assert.deepEqual
const unique=(xs,key=json)=>[...new Map(xs.map(x=>[key(x),x])).values()]
const key=e=>json(e[0].slice(0,3)), get=(a,h)=>a.find(e=>json(e[0])===json(h))
const prefix=[0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,2,1,0,7,5,1,1,102,0,0,10]
const frame=o=>[...prefix,o.length+4,1,o.length+2,0,...o,11]
const run=b=>new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(b))).exports.f()
function judge([h,,b]){
  if(h[3]!=='open')return 'context'
  const ops={a:[63,3,'+',-2,'+'],b:[63,3,-2,'+','+'],c:[63,2,'+',-1,'+'],d:[63,1,'+']}[h[4]]
  eq(run(b),64)
  if(!ops){eq(b,frame([65,191,0,65,1,106]));return null}
  eq(b,frame(ops.flatMap(x=>x==='+'?[106]:[65,x&127])))
  const s=[]
  let ok=h[5]>=ops.length
  for(const x of ops){
    s.push(x==='+'?s.pop()+s.pop():x)
    ok&&=s.length<=2&&Math.abs(s.at(-1))<=65
  }
  eq(s,[64])
  if(!ok)return null
  const out=frame([65,192,0])
  eq(run(out),64)
  return [out,h[5]-ops.length+1]
}
function replay(trace,mode,check=false){
  let a=[],size=0,count=0,yes=0,no=0,stop=0,sent=0
  function wire(x){
    const s=json(x)
    size+=Buffer.byteLength(s)
    count++
    return JSON.parse(s)
  }
  for(const [batch,input,packet,report,saved] of trace){
    const extra=wire(input), raw=a.concat(batch)
    const fail=raw.some(e=>e[0][3]==='unclear'||raw.some(f=>key(e)===key(f)&&json(e)!==json(f)))
    let result=null,actual=null
    if(fail)wire(raw)
    else{
      const b=unique(raw,key), full=mode===0?wire(b):null
      const delta=(full??b).slice(a.length).map(e=>e[0])
      const changes=full?delta:wire(delta)
      const req=changes.filter(h=>h[3]==='open').concat(extra)
      let src=full??[]
      if(!full&&req.length){
        const q=wire(mode===1?req:unique(req))
        src=wire(mode===1?q.map(h=>get(b,h)??null):b.filter(e=>q.some(h=>json(h)===json(e[0]))))
        sent+=src.filter(Boolean).length
        if(check)actual=[q,[src,src.reduce((n,e)=>n+bytes(e)+1,0)]]
      }else if(check)actual=[[],[[],0]]
      const details=mode===1?src:req.map(h=>get(src,h))
      if(details.every(Boolean)){
        result=[changes,details.map(e=>{
          const d=judge(e)
          if(d===null)no++
          else if(d!=='context')yes++
          return [e,d]
        })]
        a=b
      }
    }
    if(!result)stop++
    wire(result)
    if(check)eq(actual,packet)
    eq(result,report)
    eq(a,saved)
  }
  return {size,count,yes,no,stop,sent,records:a.length}
}
for(const [i,trace] of [rows.slice(0,16),rows.slice(16)].entries()){
  const stats=[0,1,2].map(m=>replay(trace,m,m===2))
  eq(stats.map(s=>s.size),i?[24216,21319,16540]:[18288,10621,10612])
  eq(stats.map(s=>s.count),[48,70,70])
  eq(stats.slice(1).map(s=>s.sent),[i?58:24,24])
  for(const s of stats)eq([s.yes,s.no,s.stop,s.records],i?[17,19,4,11]:[7,9,4,11])
  console.log(stats)
  const times=[[],[],[]]
  for(let i=0;i<24;i++)for(let k=0;k<3;k++){
    const m=(i+k)%3,t=performance.now()
    replay(trace,m)
    if(i>=3)times[m].push(performance.now()-t)
  }
  console.log(times.map(ts=>[5,10,15].map(i=>ts.sort((a,b)=>a-b)[i].toFixed(3))))
}
```
