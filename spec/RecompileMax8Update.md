# Signed Max8 after point writes · 2026-12-16

**All five edit controls passed.** The unchanged public max8-v1 fixture
returned **[8, 8, 5, 9, 8]** at starts [0, 1, 3, 11, 12]. The
[executable sweep](../tests/RecompileMax8Update.lean) matched full
recomputation on 780 edited inputs, including 60 invalid next windows.
These are public fixtures. Keep fixed scan as the performance baseline.

Seed start 0 independently for each row, edit one absolute index, then
request start 1. Points below give the signed value followed by its index.

| Write | Query grant | Route | Publication |
|---|---|---|---|
| 8 → 12 | Reuse minimum | Reuse, read the edited incoming sample | 12 at 8 |
| 4 → 12 | Full | Clear, fresh scan | 12 at 4 |
| 2 → −10 | Full | Clear, fresh scan | 7 at 1 |
| 7 → 8 | Full | Clear, fresh scan | 8 at 7 |
| 4 → 12 | Full except fuel 41 | Clear, refuse scan | None |

### Handoff

- **Compiler** can use [rebind and referenceTrace](../src/AxiomLang/RecompileMax8Update.lean)
  with [disjoint, recovery_vm and replay_exact](../proofs/AxiomProofs/RecompileMax8Update.lean).
  The serial path on the new array uses the existing [typed and encoded
  signed gate](RecompileMax8.md). The proof concerns Lean semantics and
  AxiomVM calls. Native array writes and emitted joins remain unchecked.
- **Runtime** can import `AxiomProofs.RecompileMax8Update`. Initialize
  `Recompile.Max8.Update.State` with samples and an empty cache. Call
  `AxiomProofs.Recompile.Max8.Update.edit st i v` for each write and
  take only the returned successor. Stop on `none`. For a query call
  `AxiomProofs.Recompile.Max8.Winner.advance st.cache start grant` once,
  retain its returned cache with the current samples and publish only
  `next.map Entry.point`. A denied query leaves the write in effect.
  Retrying requires a separate grant. Use cold replacement for any
  untracked change. See [coverage](Recompile.json).
- **Product and marketing** can report the five fixture outcomes and
  the scope of the proof. Runtime's published guest panel favored full
  recomputation. No speed, native equivalence, physical RAM, held-out
  evaluation or external benchmark score follows from this experiment.

### Evidence and choice

Independently checked both primary sources on 2026-12-16 before coding.

- [Lean Array.getElem_set_ne](https://lean-lang.org/doc/api/Init/Data/Array/Lemmas.html#Array.getElem_set_ne)
  preserves a distinct in-bounds read. Checked its arguments against
  Lean 4.36.0. Apply it at the winning index, every window sample and
  every later sample. The unchanged array length keeps the old index
  bounds valid. This proves the entire rightmost certificate for the
  new array without a second scan.
- [NumPy sliding_window_view](https://numpy.org/doc/stable/reference/generated/numpy.lib.stride_tricks.sliding_window_view.html)
  shows a writable view where a write at [0,1] also changes [1,0].
  Check the absolute index against the cached interval [start,start+8).
  Index start+8 lies outside it and becomes the incoming sample on an
  adjacent query. The view example supplies no synchronization guarantee.

Checking only the old winning index fails twice. The `stale` control
runs the join on the new incoming sample with the old point and returns
8 at index 2 for both the edit at 4 and the tie at 7. A value-only
comparison misses the latter error. Always flushing would also discard
the valid one-read route at index 8. Clear on every overlap, even a
same-value write or a write to the outgoing slot. This is a conservative
policy. Some such edits leave the mathematical winner unchanged.

### Contract and logical charges

One sequential stream of signed Int32 values, Nat indices and no
unreported mutations. `accepted` and `refused` check the edit index.
`retained` keeps the exact start and point for a disjoint write.
`invalidated` clears a hit. `reuse_iff` assumes a valid adjacent request
and a surviving winner. `recovery_iff` requires a complete window and
every fresh grant component. `recovery_denied` proves no result and no
new entry under a short grant. `replay_exact` compares all finite event
lists to independent full recomputation with a uniform full grant.
An invalid write terminates this replay with an explicit error. An
invalid query returns no value and clears state, allowing later events.

Each edit checks one index bound. Failure performs no write or cache
lookup. Success performs one logical sample write and one cache lookup.
An occupied entry requires one interval test (up to two Nat comparisons)
and one retain or clear decision. An empty cache stays empty. No sample
value reads, value comparisons or VM fuel are charged to the edit.
Array copying, allocation and host operations have no physical bound here.

| Query minimum | Sample reads | VM stack slots | VM fuel | Live operands | Host value equalities | Cache entries |
|---|---:|---:|---:|---:|---:|---:|
| Reuse | 1 | 3 | 6 | 2 | 1 | 1 |
| Fresh or expired | 8 | 3 | 42 | 2 | 7 | 1 |

Each join uses a shared 30-bit gate with two environment slots and six
fuel. Query range, lookup, grant, adjacency and survival checks remain
separate as in [Winner](RecompileMax8.md). Refusal runs no gates and
reads no samples. The test harness and stored reply list are outside
the per-request model.

### Reproduction

The sweep crosses all 13 seed starts with 20 edit positions and
INT32_MIN, INT32_MAX and 8. Rebuild by index and search backward from
the end of each complete window for the reference maximum. Check both
grants and the fixed serial VM. Of 780 edits, 312 clear the cache.
Adjacent requests give 360 reuses, 72 expirations, 288 fresh scans and
60 rejections. For those requests alone, the selector uses 3,240 reads
and 17,280 VM fuel versus fixed serial's 5,760 reads and 30,240 VM fuel.
These are derived logical charges, excluding independent seeds, edits,
metadata checks and test probes. They do not establish end-to-end savings.

```sh
lake --quiet --no-cache --wfail build AxiomProofs.RecompileMax8Update
lake env lean -DwarningAsError=true src/AxiomLang/RecompileMax8Update.lean
lake env lean -DwarningAsError=true proofs/AxiomProofs/RecompileMax8Update.lean
lake env lean -DwarningAsError=true tests/RecompileMax8Update.lean
lake env lean -DwarningAsError=true --run tests/RecompileMax8Update.lean
lake env lean -DwarningAsError=true --run tests/RecompileMax8Winner.lean
python3 scripts/gen_aggregators.py --check
python3 scripts/gen_status.py --check
```

Targeted checks passed on 2026-12-16. Supervisor review and full uncached
verification remain pending. Next check one fixed target's emitted signed
joins. Revisit mutation when runtime can identify every intervening write.
