# 2026-12-15 · Minimal ordered Pareto summaries

**Question.** How many candidates must an isolated batch forward to the
existing [selector](RecompilePareto.md) so any surrounding batches give
the exact original list? Predict that all local survivors suffice and are
necessary, that local heads lose options and that pruning shrinks traffic
on the edit workload but can fail on historical lookups.

## Evidence checked

- [VLDB Journal 2012, definition 3](https://www.cs.unibo.it/~montesi/CBD/Articoli/SkylineQueries.pdf#page=6)
  describes additivity over sets by transitivity. Adopt local filtering.
  Set union alone loses order and multiplicity required here.
- [Computing Skylines on Distributed Data, 2016-11-01](https://arxiv.org/abs/1611.00423)
  studies communication and rounds under horizontal and vertical splits.
  Use whole candidates and count transfer separately. Its communication
  lower bounds do not establish a bound for this list decoder.
- [VoS, 2026-08-26, abstract](https://arxiv.org/abs/2608.26464)
  highlights early exits within a vector comparison. Avoid inferring
  latency from candidate counts or pair bounds.

## Contract and proof

One pure checker per immutable target, contract, evidence snapshot and
metric vector. Refuse incomplete evidence and unmet hard constraints
before comparison. Input batches are complete, contiguous and in original
order. Revalidate local survivors at merge. Rechecking cannot detect
omitted candidates. Assume faithful local processing and delivery.
No execution authority, state transition or implicit fallback.

`partitioned_eq` proves exact list equality for any finite batches.
Every removed feasible challenger has a dominating local survivor.
The global filter therefore gives the same test on all forwarded
occurrences. Every global survivor passes its local test. Ties, duplicates
and first choice survive. By `context_iff`, isolated equality is necessary
and sufficient in all surrounding lists. For a decoder that just reruns
frontier, `summary_minimum` gives **L = U = local frontier length**
in candidate occurrences. Filtering cannot expand a list. At equality
the unique shortest list is the frontier itself. No bound for arbitrary
codecs, coordinated senders or unexplored programs.

## Checks and negative results

Lean 4.36.0 and Node v26.13.1. Rebuilt six owned Wide modules and ran
each in Node. All give −75. Use offline validation, two slots, magnitude
127, three spare VM steps, permission and unobserved steps. A 42-byte
offer reaches −150. In bytes and assigned fuel, [(51,12),(49,14)]
followed by [(50,12)] yields [(49,14),(50,12)]. Forwarding heads loses
(49,14). Reversing batches changes first choice. None passes the separate
36-byte replacement cap. Also tested empty batches, ties and duplicates.

Compare [Window](RecompileWindow.md) capacities 0…10 with mandatory
full retry on miss. Minimize reserved suffix records, total compact UTF-8
JSON bytes and message count separately. Reject missing measurements or
excess capacity. `Window.review_eq` covers optional reports on valid
archives. The measured tables are checked independently below. Reuse
the 13 synthetic rounds with edits, conflicts, ambiguity and missing
detail. Stress a separate workload of ten no-change rounds, requesting
each final record once in order. Both use the original wire accounting.

| Workload | Full replay bytes/messages | Two slots | Ten slots | Nondominated slots |
|---|---:|---:|---:|---|
| Edits | 10758/39 | 7915/63 | 6633/57 | 0,1,2,4,5,10 |
| History | 12171/30 | 10632/66 | 2988/50 | all |

Zero slots on history costs 12576 bytes. A summary from edits can lose
five options after changing workload. Recompute from originals.

All 1,024 contiguous partitions per workload matched a slot-ordered
sweep. Heads failed 992 and 1,023 times respectively. Across cuts,
forwarding every batch as JSON lists of IDs costs 36,864 bytes and
11,264 checker calls per workload. Local filtering sends 31,744 and
36,864 bytes but adds 8,704 and 11,264 rechecks. For local batch sizes
nᵢ and total survivors s, at most Σ nᵢ² + s² pair tests. On edits,
mean savings are five bytes per partition. For fixed discovery,
verification and migration cost D in byte equivalents and marginal
overhead M including rechecks, maintenance and rollback, strict
break-even needs more than D/(5 − M) reuses if M < 5. History has no
positive margin. No measured conversion, tokens, general quality, time
or energy. Keep offline. Next investigate exact neural factorization
with a precision boundary.

## Independent replay

Reuse the original event and Wasm oracle, splitting off the new rows
before checking the old trace.

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompilePartition AxiomProofs.RecompileWindow
lake env lean -DwarningAsError=true tests/RecompilePartition.lean
set -eo pipefail
{ lake env lean -DwarningAsError=true --run tests/RecompileWindow.lean &&
  lake env lean -DwarningAsError=true --run tests/RecompilePartition.lean; } |
  node --input-type=module -e "$(sed -n '/^```js$/,/^```$/p' spec/RecompileWindow.md | sed '1d;$d;/^const rows =/a const results=rows.splice(13);'
  sed -n '/^```js$/,/^```$/p' spec/RecompilePartition.md | sed '1d;$d')"
~~~

```js
const [modules,fuel,ids]=results.shift();
const operands=[[-25,-25,-25,0,0,0,0],[-75,75,-75,75,-75],[-25,-25,-25,0,0,0],
  [-100,100,-100,75,-50],[-100,100,-100,80,-55],[-100,-50,75]];
assert.deepEqual(ids,[2,3,4,2]);
for(const [i,xs] of operands.entries()){
  const ops=[];
  let sum=0,peak=0;
  xs.forEach((x,j)=>{
    ops.push(65,...(x>=-64 && x<=63?[x&127]:[128|(x&127),(x>>7)&127]));
    if(j) ops.push(106);
    sum+=x;
    peak=Math.max(peak,Math.abs(sum),Math.abs(x));
  });
  assert.deepEqual(modules[i],frame(ops));
  assert.equal(run(modules[i]),-75);
  assert.equal(peak>127,i===5);
  assert.equal(fuel[i],2*xs.length+2);
}
const late=history.map(e=>[[],[e[0]],true,[[],[[e,judge(e)]]],history]);
for(const trace of [rows,late]){
  const table=results.shift();
  assert.equal(table.length,11);
  let full=0;
  const costs=table.map((_,k)=>{
    let size=0,count=0,old=trace===late?history:[];
    for(const [batch,extra,scan,report,saved] of trace){
      const raw=old.concat(batch);
      const next=raw.filter((e,i)=>raw.findIndex(f=>key(f)===key(e))===i);
      const wire=[extra,report];
      if(!k) full+=bytes(scan?next:raw)+bytes(extra)+bytes(report);
      if(!scan) wire.push(raw);
      else {
        const delta=next.slice(old.length).map(e=>e[0]);
        wire.push(delta);
        const req=delta.filter(h=>h[3]==='open').concat(extra);
        const get=a=>req.map(h=>a.find(e=>json(e[0])===json(h)));
        let ans=get(next.slice(Math.max(0,next.length-k)));
        if(req.length) wire.push(req);
        if(ans.includes(undefined)){
          wire.push(null,['full'],next);
          ans=get(next);
        } else if(req.length) wire.push(ans);
        assert.deepEqual(report,ans.includes(undefined)?null:[delta,ans.map(e=>[e,judge(e)])]);
      }
      old=saved;
      size+=wire.reduce((s,x)=>s+bytes(x),0);
      count+=wire.length;
    }
    return [size,count];
  });
  assert.deepEqual(table,costs);
  // Slots strictly increase. Only earlier capacities can dominate.
  const sweep=xs=>xs.filter((x,i)=>!xs.slice(0,i).some(y=>
    costs[y].every((v,j)=>v<=costs[x][j])));
  const all=table.map((_,i)=>i),front=sweep(all);
  let lost=0,sent=0,rawBytes=0,summaryBytes=0;
  for(let m=0;m<1024;m++){
    const groups=[[]];
    for(const i of all){
      groups.at(-1).push(i);
      if(m&(1<<i)) groups.push([]);
    }
    const parts=groups.map(sweep),first=sweep(parts.map(g=>g[0]));
    assert.deepEqual(results.shift(),[parts.flat(),front,first]);
    lost+=json(first)!==json(front);
    sent+=parts.flat().length;
    rawBytes+=bytes(groups);
    summaryBytes+=bytes(parts);
  }
  console.log({full,front,lost,sent,rawBytes,summaryBytes});
}
assert.equal(results.length,0);
```
