# Exact result reuse at fresh RV64 predicate calls

2026-12-15 · Can one completed result replace a fresh signed comparison
without hiding a veto or publishing twice? Predict four hits on
`[6,6,7,7,-1,-1,6,6]`, three with the second call vetoed, identical bits
and a loss against fixed compact on both at the prices below.

## Evidence checked 2026-12-15

- [PostgreSQL master, nodeMemoize.c](https://github.com/postgres/postgres/blob/master/src/backend/executor/nodeMemoize.c)
  requires a complete entry for a hit, purges incomplete tuples and can
  bypass storage. Save only after successful compact execution. The
  [2026-11-02 wrong-result fix](https://www.postgresql.org/message-id/E1xNgvu-00000001jEV-49bP%40gemulon.postgresql.org)
  describes equal composite keys masking a changed filter parameter.
  Use all 32 input bits and recheck every other contract field affecting
  eligibility. Reject hash-only equality and multi-entry eviction machinery.
- [SQLite function auxiliary data](https://sqlite.org/c3ref/get_auxdata.html)
  permits discarding argument-associated data even during insertion.
  Unlike PostgreSQL's completed tuples this can be preparation data.
  Make retention optional and prove eviction preserves observations.
  Neither system supplies an RV64 correctness or performance bound.

## Replay contract

Call `Recompile.RV64.Predicate.memoReplay .empty bytes requests` and
thread only its returned slot to the next batch. The existing
[admission check](RecompileRV64Predicate.md) pins version 1, typed intent,
compiled mask, pair and single bytes, dead a1, fuel 2 and 1, and 1–8
fresh signed i32 inputs. A failed preflight returns the prior slot and
no events, even on a bad last request. Only the nine-byte predicate
comes from the proposer. The other inputs and veto belong to the caller.

A hit requires exact key equality, renewed eligibility and no veto.
A miss uses `Adaptive.step` once. Empty starts warm to validate immediately
if funded. Without credit it runs the authorized pair and stays empty.
A saved entry reuses its checked block on changed input, replacing the bit.
A veto skips the hit, charges preparation, runs the pair once and clears
the slot before the next call. There is no retry after an external effect.

`memo_lookup` uses a proof of completed execution and `Adaptive.step_sound`
through `RV64.recompile_sound`. `memo_reference` and `memo_replay_sound`
give exactly one masked observation per request in order, zero spare
fuel and the signed count. A hit returns that observation directly,
with no RV64 body or spendable fuel refund. `memo_evict` allows dropping
the entry at any batch boundary. `memo_bounds` bounds each event count
and alerts by eight and body words by sixteen. The slot contains a tag,
one i32 key and a bit. Proof witnesses erase. No external slot import.
Assume serialized handoff, immutable inputs and correct caller liveness.
These results exclude transport, physical memory layout, corruption,
concurrency, post-effect rollback, guest isolation and boot.

## Reproduction and result

~~~sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileRV64Memo
lake env lean -DwarningAsError=true src/AxiomLang/RecompileRV64Memo.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileRV64Memo.lean
lake env lean -DwarningAsError=true tests/RecompileRV64Memo.lean
lake env lean -DwarningAsError=true --run tests/RecompileRV64Memo.lean
~~~

Both predicted traces gave `[1,1,0,0,1,1,1,1]` and six alerts. Checks
compared typed evaluation, encoded VM, fresh pair, fixed compact with
veto and memo observations. Twelve refusals preserved a subsequent
unfunded hit, covering bad versioned input, wrong threshold, malformed
blocks, live scratch, fuel and batch bounds. Separate controls exercised
signed extrema, 6 versus 262, changed keys with equal answers and
unfunded recovery after invalidation.

| Eight calls from empty | Hits | Body words | Memo units | Fixed units |
|---|---:|---:|---:|---:|
| Requested stream | 4 | 4 | 118 | 112 |
| Second call vetoed | 3 | 6 | 152 | 127 |
| Alternating 6 and 7 | 0 | 8 | 174 | 112 |
| Three 6, three 7, two 6 | 5 | 3 | 104 | 112 |
| Eight 6 | 7 | 1 | 76 | 112 |

Illustrative units per accepted batch include 12 for admission, setup 4,
dispatch and publication 2 per call, recovery 5 per veto and 10 per body
word. The prevalidated fixed single uses the pair on veto. Memo adds 3
per eligibility and lookup, 8 per fresh validation, 2 per certificate
reuse, 2 per write including replacement and 1 per veto invalidation.
`memo_break_even` requires hit savings to exceed these extras plus one
word per non-veto pair. For eight funded clean calls from empty this
means five hits or more. At lookup 10 even seven hits cost 132 against
112. `memo_no_gain` rules out a strict win for any admitted trace when
lookup costs at least a word. No empirical timing or adaptive gain claim.

Keep fixed compact as the guest comparator. Runtime can replay these
rows and measure actual dispatch, recovery, full image, stack and RAM.
Report guest publications independently of emulator entry logs. No
model or guest ran here. Move to an input-dependent service workload
before investing in more cache policies.
