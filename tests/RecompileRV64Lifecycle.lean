import AxiomProofs.RecompileRV64Lifecycle

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace RecompileRV64LifecycleTests

-- Same immutable fixture as RecompileRV64Fair, with external release times.
private def samples (t : Bool) : List Int :=
  if t then [7,9,6,-1,0,10,8,7,-8,6,2,0,6,-128,-3,9,7,11,10,8,8,5,127]
  else [-128,-2,0,6,6,-7,1,5,7,8,9,127,7,8,12,10,-3,4,7,-1,1,8,6]

private def bank (fault : Option Nat) (t : Bool) (i : Nat) : Entry :=
  let x := fun j => BitVec.ofInt 32 ((samples t)[i+j]?.getD 0)
  let q := { fixture (x 7) with veto := !t && fault == some i }
  ⟨⟨if t then 1 else 0, i.toUInt16, [x 0,x 1,x 2,x 3,x 4,x 5,x 6], q, rfl⟩, rfl, rfl⟩

private def load (t : Bool) (n : Nat) := List.replicate n (Command.work (.arrive t))
private def polls (n : Nat) := List.replicate n (Command.work .poll)
private def add := Command.manage (.add fairId true)
private def enable := Command.manage (.enable true false)
private def paused := load false 4 ++ [.work .poll, .work (.arrive true), .work .poll, .work .pause]
private def controls : List Command := [add,enable,.manage .disable,.manage .revert]
private def short := paused ++ controls ++ polls 3
private def full := load false 8 ++ polls 5 ++ load true 4 ++ [add,enable] ++ polls 7 ++
  load false 8 ++ load true 8 ++ [.manage .disable] ++ polls 2 ++ [enable] ++ polls 14 ++
  load true 4 ++ [.manage .revert] ++ polls 4

private def rates : Schedule.Tariff := ⟨⟨4,10,2,8,2,5⟩,2,3,4,1,5,3,1,6⟩
private def prices : Tariff := ⟨rates.calls,3,10,4,3,1⟩

#guard
  let b := bank (some 2)
  let s := (lifecycle b fairId {} paused).1
  let staged := liveTick b fairId s add
  let on := liveTick b fairId staged.next enable
  let off := liveTick b fairId on.next (.manage .disable)
  let back := liveTick b fairId off.next (.manage .revert)
  let r := lifecycle b fairId back.next (polls 3)
  s.queues.active == ⟨false,2,1⟩ && s.queues.b.depth == 1 &&
    [staged,on,off,back].map Receipt.event ==
      [some .added,some .enabled,some .disabled,some .reverted] &&
    [staged,on,off,back].all (fun u => u.publication.isNone &&
      u.next.queues.active == s.queues.active &&
      u.next.queues.a.cache.map Cache.cursor == some 1) &&
    [staged,on,off,back].map (fun u => u.next.policy fairId) == [.four,.fair,.four,.four] &&
    (liveTick b fairId off.next enable).next.phase == .enabled &&
    (liveTick b fairId back.next enable).event == some .rejected &&
    r.1.queues.drained && r.2.map (fun e => (e.job,e.ordinal,e.tag,e.waited,
      e.result.recovered,e.result.reports.length,e.result.published)) ==
      [(false,2,0,2,true,9,[6]),(true,0,4,1,false,8,[3]),(false,3,4,0,false,1,[5])]

-- The same control errors must preserve the waiting B head and pending A retry.
#guard
  let b := bank (some 2)
  let s := (lifecycle b fairId {} (paused ++ [add,enable])).1
  let errors : List (PolicyId × Change × Schedule.Event) :=
    [(fairId, .add ⟨2,2⟩ true, .rejected), (fairId, .add ⟨1,3⟩ true, .rejected),
     (⟨1,3⟩, .add ⟨1,3⟩ true, .rejected), (⟨1,3⟩, .enable true false, .rejected),
     (fairId, .add fairId false, .exhausted), (fairId, .enable false false, .exhausted),
     (fairId, .enable true true, .rolledBack)]
  errors.all fun (pin,op,event) =>
    let r := liveTick b pin s (.manage op)
    let stale := liveTick b fairId r.next enable
    let tail := lifecycle b fairId stale.next (polls 3)
    r.publication.isNone && r.event == some event && r.next.phase == .builtin &&
      stale.event == some .rejected && tail.1.queues.drained &&
      tail.2.map (fun e => (e.job,e.waited,e.result.recovered,e.result.published)) ==
        [(false,2,true,[6]),(true,1,false,[3]),(false,0,false,[5])]

-- Activation changes the next fresh dispatch, never the grant in progress.
#guard
  let b := bank none
  let s := (lifecycle b fairId {} (paused ++ [add,enable])).1
  let good := lifecycle b fairId s (polls 2)
  let reset := { s.queues with active := { s.queues.active with waited := 0 } }
  let bad := lifecycle b fairId { s with queues := reset } (polls 2)
  good.2.map (fun e => (e.job,e.tag,e.waited)) == [(false,0,2),(true,1,1)] &&
    bad.2.map Publication.job == [false,false]

-- Both slots are hot. Restore fixed four during B's unfinished grant.
-- B finishes its grant before the choice of A's next quantum changes.
#guard
  let b := bank none
  let s := (lifecycle b fairId {} (load false 4 ++ load true 4 ++ [add,enable] ++ polls 3)).1
  let follow := fun (ops : List Command) =>
    (lifecycle b fairId s (ops ++ polls 2)).2.map fun e =>
      (e.job,e.ordinal,e.tag,e.waited,e.result.slid,e.result.reports.length)
  let restored := [(true,1,0,2,true,1),(false,2,4,1,true,1)]
  s.queues.active == ⟨true,1,1⟩ && s.queues.a.cache.map Cache.cursor == some 1 &&
    s.queues.b.cache.map Cache.cursor == some 0 &&
    follow [] == [(true,1,0,2,true,1),(false,2,2,1,true,1)] &&
    follow [.manage .disable] == restored && follow [.manage .revert] == restored &&
    follow [.manage (.enable true true)] == restored

#guard
  let w := (bank none false 0).window
  let wrong := Recompile.RV64.emit ⟨8,rfl⟩ .single
  [{ w.last with fuel := 1 }, { w.last with source := original.dropLast },
    { w.last with offer := some (target ++ [0],1) }].all (fun q =>
      (acceptWindow { w with last := q }).isNone) &&
  [{ w.last with live := true }, { w.last with offer := some (target.dropLast,1) },
    { w.last with offer := some (wrong,1) }].all fun q =>
    match acceptWindow { w with last := q } with
    | none => false
    | some a =>
      let r := lifecycle (fun _ _ => a) fairId {} [add,enable,.work (.arrive false),.work .poll]
      r.2.length == 1 && r.2.all fun e => e.result.published == [8] &&
        e.result.reports.all (fun x => x.block == some (original,2))

-- Publication age counts all intervening publications, including older
-- jobs on the same FIFO. Arrival indices are external to the scheduler.
private def arrival (large t : Bool) (i : Nat) :=
  if large then
    if t then (if i < 4 then 5 else if i < 12 then 12 else 28)
    else if i < 8 then 0 else 12
  else if t then 1 else 0

private def check (large : Bool) (fault : Option Nat) (es : List Publication) : IO Unit := do
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  unless Recompile.Mask.fromBits bits == some mask do throw (IO.userError "lift")
  let mut a := 0
  let mut b := 0
  let mut waitA := 0
  let mut waitB := 0
  let n := if large then 16 else 4
  let m := if large then 16 else 1
  for e in es do
    let i := if e.job then b else a
    let k := a+b
    let readyA := a < n && arrival large false a ≤ k
    let readyB := b < m && arrival large true b ≤ k
    waitA := if e.job && readyA then waitA + 1 else 0
    waitB := if !e.job && readyB then waitB + 1 else 0
    unless (if e.job then readyB else readyA) && e.ordinal == i &&
        e.waited == max waitA waitB && e.waited ≤ 2 &&
        e.result.recovered == (!e.job && fault == some i) do
      throw (IO.userError "FIFO, wait or retry")
    let mut count := 0
    for x in ((samples e.job).drop i).take 8 do
      let some (.inl (.ok (.int v))) := AxiomVM.runEncoded 3 6 [.int x] bits
        | throw (IO.userError "VM")
      unless v == (if x < 7 then 1 else 0) do throw (IO.userError "signed")
      count := count + v.toNat
    unless e.result.published == [count] do throw (IO.userError "publication")
    if e.job then b := b + 1 else a := a + 1
  unless a == n && b == m do throw (IO.userError "incomplete")

private def row (large : Bool) (fault : Option Nat) (fixed : Option Quantum) : IO (List Nat) := do
  let cs := if large then full else short
  let work := workload cs
  let table := bank fault
  let (s,es,extra) : System × List Publication × Nat := match fixed with
    | none =>
      let r := lifecycle table fairId {} cs
      (r.1.queues,r.2,premium rates table fairId {} cs)
    | some q =>
      let r := run table q {} work
      (r.1,r.2,if q == Quantum.fair then rates.observation * dispatches r.2 else 0)
  unless s.drained do throw (IO.userError "drain")
  check large fault es
  let ages := es.zipIdx.map fun (e,k) => (e.job,k - arrival large e.job e.ordinal)
  let peak := fun t => ((ages.filter (·.1 == t)).map Prod.snd).foldl max 0
  let os := es.map Publication.result
  let rs := os.flatMap Outcome.reports
  return [dispatches es, changes es, es.countP (·.waited == 2), peak false, peak true,
    (ages.map Prod.snd).sum, rs.countP (·.work == .check), rs.countP (·.work == .reuse),
    words os, extra, bill prices rates work es extra]

-- Dispatches, changes, waits at two, worst A and B age, sum of ages,
-- validations, reuses, body words, policy overhead, total charge.
private def expected (large veto : Bool) : List (List Nat) :=
  let extra := if veto then (if large then 192 else 198) else 0
  if large then
    let w := if veto then 62 else 46
    [[32,23,0,14,15,172,2,44,w,0,1628+extra], [16,11,9,13,15,172,2,44,w,0,1532+extra],
     [13,11,9,15,13,172,2,44,w,0,1523+extra], [15,13,7,15,14,172,2,44,w,30,1567+extra],
     [15,13,7,15,14,172,2,44,w,84,1621+extra]]
  else
    let (c,r,w) := if veto then (3,16,35) else (2,17,19)
    [[5,2,0,4,0,9,c,r,w,0,438+extra], [3,2,0,4,1,9,c,r,w,0,432+extra],
     [3,2,1,4,2,9,c,r,w,0,432+extra], [3,2,1,4,2,9,c,r,w,6,438+extra],
     [3,2,1,4,2,9,c,r,w,30,462+extra]]

def replay : IO Unit := do
  for large in [false,true] do
    for fault in [none, some (if large then 15 else 2)] do
      let rows ← [some .one, some .two, some .four, some .fair, none].mapM (row large fault)
      unless rows == expected large fault.isSome do throw (IO.userError "age or cost regression")
      IO.println s!"{large} {fault} {rows}"

end RecompileRV64LifecycleTests

def main : IO Unit := RecompileRV64LifecycleTests.replay
