import AxiomProofs.RecompileRV64PredicateLifecycle

open Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Predicate.CountReplay.Learning
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged.Lifecycle
open Recompile.RV64.Adaptive (fixture original target)
open Recompile.RV64.Adaptive.Rolling (Mode Cache)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery (calls)

namespace RecompileRV64PredicateLifecycleTests

private def samples (j : Bool) : List Int :=
  if j then [7,9,6,-1,0,10,8,7,-8,6,2,0,6,-128,-3,9,7,11,10,8,8,5,127,
    -4,6,-1,5,0,-2,8,7,9,12,8,6,-7,127,-128]
  else [-128,-2,0,6,6,-7,1,5,7,8,9,127,7,8,12,10,-3,4,7,-1,1,8,6,
    8,9,11,127,7,-5,6,0,-1,6,-128,7,10,5,4]

-- Runtime m for training, p for changing work, including the yield control.
private def start (train j : Bool) (i : Nat) :=
  if train then (if j then 2*i else i)
  else i + (if j then min i 8 else i - min i 8)

private def frame (train j : Bool) (i : Nat) : Frame :=
  let k := start train j i
  let x := fun d => BitVec.ofInt 32 ((samples j)[k+d]?.getD 0)
  ⟨⟨if j then 1 else 0,k.toUInt16,[x 0,x 1,x 2,x 3,x 4,x 5,x 6],fixture (x 7),rfl⟩,
    none,none⟩

private def request (train : Bool) : Request :=
  let batch := fun j => Batch.mk 1 512 ((List.range 16).map (frame train j))
  ⟨"1:i32:x<7".toUTF8.data.toList,batch false,batch true⟩

private def change (q : Request) (j : Bool) (i : Nat) (f : Frame) :=
  let edit := fun (b : Batch) => { b with frames := b.frames.set i f }
  if j then { q with right := edit q.right } else { q with left := edit q.left }

private def count (train j : Bool) (i : Nat) :=
  ((((samples j).drop (start train j i)).take 8).filter (· ≤ 6)).length

private def rates : Tariff :=
  ⟨⟨⟨⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩,5,16,2,3⟩,12,3⟩,1,2,4,2⟩

private def body (r : Receipt) :=
  let words := fun j => Recompile.RV64.Adaptive.Schedule.words (calls (r.log.job j))
  words false + words true

private def key (s : Option Cache) :=
  s.map fun c => (c.stream,c.cursor,c.overlap,c.bits,c.count,c.selector.count)

private def prior : Scores := ⟨0,15⟩
private def changed : Scores := ⟨7,8⟩

private def ids := "ABCDEFGabHcdIJefKLghMNijOPklmnop".toList
private def tags := "40004004044040404040404040400040".toList

private def window (j : Bool) (i : Nat) :=
  ((samples j).drop (start false j i)).take 8

-- Rebuild the entire cache key from signed samples and the independent
-- FIFO cursor. Neither the candidate count nor its bits seed the oracle.
private def expectedKey (j : Bool) (i : Nat) (selector := 2) :=
  let xs := window j i
  (if j then (1 : UInt8) else 0,(start false j i).toUInt16,
    xs.tail.map (BitVec.ofInt 32),xs.map (fun x => decide (x ≤ 6)),count false j i,selector)

private def position (n : Nat) : Bool × Nat :=
  let id := ids[n-1]?.getD '!'
  let j := id.isLower
  (j,id.toNat - (if j then 97 else 65))

private def verify (r : Lifecycle.Result) (fault : Nat) (stopRetry noCredit dump : Bool) :
    IO Unit := do
  let l := r.receipt.log
  let n := if stopRetry then fault else 32
  unless r.audit.length == n && l.events.length == n && r.receipt.tickets.length == n &&
      r.receipt.committed.length == n - stopRetry.toNat &&
      l.failed == (if stopRetry then some (position fault).1 else none) do
    throw (IO.userError "terminal prefix")
  let mut a : Option Nat := none
  let mut b : Option Nat := none
  let mut seen := (0,0)
  for t in r.receipt.tickets, (job,x) in l.events, u in r.audit, k in [1:n+1] do
    let (j,i) := position k
    let old := if j then b else a
    let off := 13 ≤ k && k ≤ 16
    let retry := k == fault && !noCredit
    let failed := retry && stopRetry
    let y := count false j i
    let shift := (old.map fun z => start false j i - start false j z).getD 0
    let width := if shift == 0 then 8 else shift
    let cold := k == fault && noCredit
    let selector := if retry then 0 else if cold then 1 else 2
    let label := if failed then Event.idle else match k with
      | 12 => .disabled | 14 => .rejected | 16 => .restored | _ => .idle
    unless job == j && t.job == j && t.ordinal == i && i == (if j then seen.2 else seen.1) &&
        tags[k-1]?.map Char.toNat == some (48 + t.tag) && t.waited ≤ 2 &&
        u.event == label && u.mode == (if off then .compact else .rolling) &&
        x.shifted == shift && x.reports.length == width + 8 * retry.toNat &&
        x.first == some (if retry then y ^^^ 1 else y) &&
        x.second == (if retry then some (if failed then y ^^^ 2 else y) else none) &&
        mark (some x) == (if failed then .refuse else .publish y retry) &&
        key x.install == (if failed then none else some (expectedKey j i selector)) do
      throw (IO.userError s!"ticket, draft or result at {k}")
    let xs := ((window j i).drop (8-width)) ++ (if retry then window j i else [])
    for input in xs, z in x.reports, d in [0:x.reports.length] do
      let pair := cold || d ≥ width
      let check := d == 0 && old.isNone && !cold
      let some (code,fuel) := z.block | throw (IO.userError "missing block")
      let some (v,scratch,left) := z.result | throw (IO.userError "missing result")
      unless (code,fuel) == (if pair then (original,2) else (target,1)) &&
          z.work == (if pair then .skip else if check then .check else .reuse) &&
          v.toNat == (decide (input ≤ 6)).toNat && scratch.toNat == (if pair then 7 else 100) &&
          left == 0 do throw (IO.userError s!"selector at {k}/{d}")
      if dump then IO.println s!"[{input},{code},{fuel},{v.toNat},{scratch.toNat},{left}]"
    unless failed do
      let save := if off || retry || cold then none else some i
      if j then
        b := save
        seen := (seen.1,seen.2+1)
      else
        a := save
        seen := (seen.1+1,seen.2)
      if k == 12 then
        unless seen == (8,4) do throw (IO.userError "release")
        a := none
        b := none
    let completed := seen.1 + seen.2
    let paused := 12 ≤ completed && completed < 16
    unless u.after.mode == (if paused then .compact else .rolling) &&
        key (u.after.slots false) == a.map (fun z => expectedKey false z) &&
        key (u.after.slots true) == b.map (fun z => expectedKey true z) do
      throw (IO.userError s!"retained state after {k}")
  for j in [false,true] do
    let len := if j then seen.2 else seen.1
    unless key (l.slots j) == (if j then b else a).map (fun z => expectedKey j z) &&
        (l.job j).published == (List.range len).map (count false j) do
      throw (IO.userError "final slot or committed prefix")

private def compare (old : Scores) (fault : Nat) (stopRetry := false) (noCredit := false)
    (dump := false) : IO (List Nat) := do
  let (j,i) := position fault
  let y := count false j i
  let f := frame false j i
  let altered := if noCredit then {f with window.last.checkCredit := false} else
    {f with first := some (y ^^^ 1).toUInt8,
            second := if stopRetry then some (y ^^^ 2).toUInt8 else none}
  let q := if fault == 0 then request false else change (request false) j i altered
  let (s,some r) := replayLifecycle old q | throw (IO.userError "unexpected denial")
  unless s == (if stopRetry then prior else changed) do throw (IO.userError "scores")
  verify r fault stopRetry noCredit dump
  let some w := prepare q | throw (IO.userError "preflight")
  let mut costs := [bill rates q r]
  let probes := r.audit.countP fun u => u.event == .rejected || u.event == .restored
  let mut words := [body r.receipt + 2 * probes]
  for mode in [Mode.rolling,.compact] do
    let m := modes mode mode
    let fixed := service policy m w
    unless fixed.log.trace == r.receipt.log.trace && fixed.tickets == r.receipt.tickets &&
        fixed.committed == r.receipt.committed && fixed.log.failed == r.receipt.log.failed do
      throw (IO.userError "different application effects")
    costs := costs ++ [price rates policy q m fixed]
    words := words ++ [body fixed]
  return costs ++ words

#guard diagnostic true == some (List.replicate 7 true ++ [false],7) &&
  diagnostic false == some (List.replicate 6 true ++ [false,true],7) && !probe true && probe false

def check (dump : Bool) : IO Unit := do
  let (old,some m) := replayStaged policy cold (request true) | throw (IO.userError "training")
  unless m.complete && old == prior do throw (IO.userError "training scores")
  if dump then
    let _ ← compare old 17 false false true
    return
  let q := request false
  let f := frame false true 15
  let x := f.window.last
  let bad := fun y => change q true 15 {f with window.last := y}
  for b in [bad {x with source := original.dropLast},bad {x with live := true},
      bad {x with fuel := 1},bad {x with offer := some ([0x13,0x25,0x85,0],1)},
      {q with source := encode 8},{q with source := encode 7 ++ [0]},
      {q with left.bodyBudget := 511},{q with right.revision := 2}] do
    let (s,r) := replayLifecycle old b
    unless s == old && r.isNone do throw (IO.userError "denial")
  let clean ← compare old 0
  let unfunded ← compare old 17 false true
  unless clean == [3186,2524,4994,102,61,256] && unfunded == [3334,2524,4994,116,61,256] do
    throw (IO.userError "clean or unfunded prices")
  IO.println s!"clean {clean} no credit {unfunded}"
  for (k,expected) in [(12,[1338,1322,2168,45,45,112]),(13,[1524,1400,2338,53,46,120]),
      (14,[1678,1473,2485,61,48,128]),(15,[1885,1553,2639,71,50,136]),
      (16,[2039,1626,2786,79,52,144]),(17,[2261,1706,2940,89,54,152]),
      (19,[2506,1859,3241,99,58,168]),(32,[3377,2717,5187,118,77,272])] do
    let retry ← compare old k
    let stopped ← compare old k true
    let recovery := if k == 32 then [3380,2718,5188,118,77,272]
      else if k == 17 || k == 19 then [3470,2724,5194,124,77,272]
      else [3380,2724,5194,118,77,272]
    unless retry == recovery && stopped == expected do throw (IO.userError s!"prices at {k}")
    IO.println s!"{k} retry {retry} stop {stopped}"

end RecompileRV64PredicateLifecycleTests

def main (args : List String) := RecompileRV64PredicateLifecycleTests.check (args == ["blocks"])
