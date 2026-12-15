import AxiomProofs.RecompileRV64PredicateStaged

open Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Predicate.CountReplay.Learning
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave
open Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged
open Recompile.RV64.Adaptive (fixture original)
open Recompile.RV64.Adaptive.Rolling (Mode Cache)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open AxiomProofs.Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery (calls)

namespace RecompileRV64PredicateStagedTests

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

private def pin (p : Policy) : String × String :=
  match p.dynamic,p.yield12 with
  | true,false => ("ABCDEFGaHbcdeIJfgKLhiMNjkOlPmnop","40004001240002020202020201144000")
  | true,true => ("ABCDEFGaHbcdIJefKLghMNijOPklmnop","40004001240020202020202020400040")
  | false,false => ("ABCDEFGabHcdefIJghKLijMNklOPmnop","40004004044000404040404040404000")
  | false,true => ("ABCDEFGabHcdIJefKLghMNijOPklmnop","40004004044040404040404040400040")

private def pinned (p : Policy) (train : Bool) (r : Receipt) : Bool := Id.run do
  let (ids,tags) := pin p
  let mut a := 0
  let mut b := 0
  for (t,(id,tag)) in r.tickets.zip (ids.toList.zip tags.toList) do
    let j := id.isLower
    let i := if j then b else a
    unless t.job == j && t.ordinal == i && id.toNat == (if j then 97 else 65) + i &&
        tag.toNat == 48 + t.tag && t.waited ≤ 2 do return false
    if j then b := b+1 else a := a+1
  let expected := r.tickets.map fun t => (t.job,Mark.publish (count train t.job t.ordinal) false)
  return a == 16 && b == 16 && r.complete && r.log.trace == expected

private def rates : Tariff :=
  ⟨⟨⟨⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩,5,16,2,3⟩,12,3⟩,1,2,4,2⟩

private def body (r : Receipt) :=
  let words := fun j => Recompile.RV64.Adaptive.Schedule.words (calls (r.log.job j))
  words false + words true

private def compare (p : Policy) (old : Scores) (q : Request) (r : Receipt) : IO (List Nat) := do
  let some w := prepare q | throw (IO.userError "preflight")
  let m := modes .rolling .rolling
  let f := service p m w
  unless f.tickets == r.tickets && f.committed == r.committed && f.log.trace == r.log.trace &&
      f.log.failed == r.log.failed do throw (IO.userError "different effects")
  return [price rates p q (learned old) r + overhead rates r.log,price rates p q m f,
    body r,body f]

private def key (s : Option Cache) :=
  s.map fun c => (c.stream,c.cursor,c.overlap,c.bits,c.count,c.selector.count)

private def prior : Scores := ⟨0,15⟩
private def changed : Scores := ⟨7,8⟩

-- Export only the actual calls for a failed retry immediately after
-- publication 12. No file or device access is needed by the fixture.
private def blocks (r : Receipt) : IO Unit := do
  for t in r.tickets, (j,a) in r.log.events do
    let w := ((samples j).drop (start false j t.ordinal)).take 8
    let xs := (if a.shifted == 0 then w else w.drop (8-a.shifted)) ++
      (if a.second.isSome then w else [])
    unless xs.length == a.reports.length do throw (IO.userError "call count")
    for x in xs, z in a.reports do
      let some (code,fuel) := z.block | throw (IO.userError "block")
      let some (v,u,k) := z.result | throw (IO.userError "registers")
      IO.println s!"[{x},{code},{fuel},{v.toNat},{u.toNat},{k}]"

private def probe (p : Policy) (clean : Receipt) (n : Nat) (stop : Bool)
    (dump := false) : IO (List Nat) := do
  let some t := clean.tickets[n]? | throw (IO.userError "missing ticket")
  let j := t.job
  let i := t.ordinal
  let expected := count false j i
  let first := (expected ^^^ 1).toUInt8
  let second := (expected ^^^ 2).toUInt8
  let q := change (request false) j i { frame false j i with
    first := some first, second := if stop then some second else none }
  let (s,some r) := replayStaged p prior q | throw (IO.userError "fault denied")
  let some (_,a) := r.log.events[n]? | throw (IO.userError "missing retry")
  unless a.first == some first.toNat && a.second == some (if stop then second.toNat else expected) &&
      (a.reports.reverse.take 8).map (·.block) == List.replicate 8 (some (original,2)) &&
      r.log.events.countP (·.2.second.isSome) == 1 do throw (IO.userError "private pair")
  if stop then
    unless s == prior && !r.complete && r.log.failed == some j && a.install.isNone &&
        r.tickets == clean.tickets.take (n+1) && r.committed == clean.tickets.take n &&
        r.log.trace == clean.log.trace.take n ++ [(j,.refuse)] do
      throw (IO.userError s!"terminal at {n}")
    for k in [false,true] do
      let len := r.committed.countP (·.job == k)
      let before := ((clean.log.job k).rows.take len).getLast?.join.bind Attempt.install
      unless key (r.log.job k).slot == key before &&
          (r.log.job k).published == (List.range len).map (count false k) do
        throw (IO.userError s!"retained slot or prefix at {n}")
  else
    unless s == changed && r.complete && r.committed == clean.tickets &&
        r.log.trace == clean.log.trace.set n (j,.publish expected true) do
      throw (IO.userError s!"recovery at {n}")
  if dump then blocks r
  compare p prior q r

#guard
  let s := (replayStaged ⟨true,false⟩ cold (request false)).2
  s.any fun r => (r.committed.take 8).map Ticket.job == List.replicate 7 false ++ [true]

-- Train m, then the six failed p replays, then recover on ticket 13.
-- Every stop retains the same scores for the next invocation.
private def totals (p : Policy) : List Nat :=
  match p.dynamic,p.yield12 with
  | true,false => [18352,14768,718,434]
  | true,true => [18216,14706,711,433]
  | false,false => [18150,14566,718,434]
  | false,true => [18078,14568,711,433]

def check (dump : Bool) : IO Unit := do
  let q := request false
  let f := frame false true 15
  let x := f.window.last
  let bad := fun y => change q true 15 {f with window.last := y}
  for b in [bad {x with source := original.dropLast},bad {x with live := true},
      bad {x with fuel := 1},bad {x with offer := some ([0x13,0x25,0x85,0],1)},
      {q with source := encode 8},{q with source := encode 7 ++ [0]},
      {q with left.bodyBudget := 511},{q with right.revision := 2},
      {q with left.frames := q.left.frames.take 15},{q with right.frames := f :: q.right.frames}] do
    let (s,r) := replayStaged ⟨true,false⟩ prior b
    unless s == prior && r.isNone do throw (IO.userError "admission")
  for p in [Policy.mk true false,⟨true,true⟩,⟨false,false⟩,⟨false,true⟩] do
    let (old,some train) := replayStaged p cold (request true) | throw (IO.userError "train")
    let (s,some clean) := replayStaged p old q | throw (IO.userError "clean")
    unless old == prior && s == changed && pinned p true train && pinned p false clean do
      throw (IO.userError "release, ordinal, tag or signed count")
    if dump then
      if p.dynamic then
        let _ ← probe p clean 12 true true
      continue
    let cost ← compare p cold (request true) train
    let plain ← compare p old q clean
    -- An empty prefix and an exhausted ticket budget can both be terminal.
    for i in [0,31] do
      let _ ← probe p clean i true
    let veto := change q true 15 {f with window.last.veto := true}
    let (v,some recovered) := replayStaged p old veto | throw (IO.userError "veto")
    unless v == changed && recovered.complete && recovered.committed == clean.tickets &&
        recovered.log.trace == clean.log.trace.set 31 (true,.publish (count false true 15) true) do
      throw (IO.userError "veto recovery")
    let mut stops := []
    let mut retries := []
    for i in [4,5,11,12,27,28] do
      stops := stops ++ [← probe p clean i true]
      retries := retries ++ [← probe p clean i false]
    let some recovered := retries[3]? | throw (IO.userError "missing control")
    let sum := (stops ++ [recovered]).foldl (List.zipWith (· + ·)) cost
    let [a,b,61,61] := cost | throw (IO.userError "training bodies")
    unless sum == totals p && plain == [a + 1226,b,158,61] do
      throw (IO.userError s!"accounting {sum} {plain}")
    IO.println s!"{repr p} total {sum} clean {plain} stop {stops} retry {retries}"

end RecompileRV64PredicateStagedTests

def main (args : List String) := RecompileRV64PredicateStagedTests.check (args == ["blocks"])
