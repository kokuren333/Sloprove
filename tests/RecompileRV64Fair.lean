import AxiomProofs.RecompileRV64Fair

open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Schedule.Resume.Fair

namespace RecompileRV64FairTests

-- Signed sample prefixes for the 16 consecutive starts of each runtime FIFO.
private def samples (t : Bool) : List Int :=
  if t then [7,9,6,-1,0,10,8,7,-8,6,2,0,6,-128,-3,9,7,11,10,8,8,5,127]
  else [-128,-2,0,6,6,-7,1,5,7,8,9,127,7,8,12,10,-3,4,7,-1,1,8,6]

private def bank (fault : Option Nat) (t : Bool) (i : Nat) : Entry :=
  let x := fun j => BitVec.ofInt 32 ((samples t)[i+j]?.getD 0)
  let q := { fixture (x 7) with veto := !t && fault == some i }
  ⟨⟨if t then 1 else 0, i.toUInt16, [x 0,x 1,x 2,x 3,x 4,x 5,x 6], q, rfl⟩, rfl, rfl⟩

private def load (t : Bool) (n : Nat) := List.replicate n (Action.arrive t)
private def polls (n : Nat) := List.replicate n Action.poll
private def first := load false 4 ++ polls 3 ++ [.arrive true]
private def late := first ++ [.poll, .pause, .poll]
private def full := load false 8 ++ polls 5 ++ load true 4 ++ polls 7 ++
  load false 8 ++ load true 8 ++ polls 16 ++ load true 4 ++ polls 4
private def choices : List Quantum := [.one, .two, .four, .fair]

#guard
  let w := (bank none false 0).window
  [{ w.last with fuel := 1 }, { w.last with source := original.dropLast },
    { w.last with offer := some (target ++ [0],1) }].all fun q =>
      (acceptWindow { w with last := q }).isNone

#guard
  let w := (bank none false 0).window
  let wrong := Recompile.RV64.emit ⟨8,rfl⟩ .single
  [{ w.last with live := true }, { w.last with offer := some (target.dropLast,1) },
    { w.last with offer := some (wrong,1) }].all fun q =>
    let o := execute .rolling none { w with last := q }
    o.published == [8] && o.reports.all fun r => r.block == some (original,2)

#guard
  let b := bank (some 3)
  let pre := (run b .fair {} first).1
  let w := (b false 3).window
  let aborted := commit pre.a.cache (stage .rolling pre.a.cache w) w.last.veto
  let paused := run b .fair pre [.poll,.pause]
  let done := run b .fair paused.1 [.poll]
  pre.active == ⟨false,1,0⟩ && pre.b.depth == 1 && aborted.published.isEmpty &&
    aborted.next.map Cache.cursor == some 2 && paused.1.a.cursor == 4 &&
    paused.1.b.cursor == 0 && paused.1.b.cache.isNone && paused.1.active == ⟨true,0,0⟩ &&
    paused.2.map (fun e => (e.job,e.ordinal,e.tag,e.waited,e.result.published,
      e.result.recovered,e.result.reports.length)) == [(false,3,0,1,[5],true,9)] &&
    done.2.map (fun e => (e.job,e.ordinal,e.tag)) == [(true,0,4)] && done.1.drained

-- Exhaust exactly four. Another poll must not issue a phantom dispatch.
#guard
  let r := run (bank none) .fair {} (load false 4 ++ polls 5)
  r.1.drained && r.1.active.left == 0 && r.2.map Publication.tag == [4,0,0,0]

#guard
  let r := run (bank none) .fair {} (load true 17 ++ polls 17)
  r.1.drained && r.1.b.released == 16 && r.1.b.cursor == 16 && r.2.length == 16

-- The peer arrived during a long grant. Erasing the wait on pause permits
-- a third intervening publication while B is ready.
#guard
  let b := bank (some 2)
  let pre := run b .fair {} (load false 4 ++ [.poll,.arrive true,.poll,.pause])
  let good := run b .fair pre.1 [.poll,.pause,.poll]
  let bad := run b .fair { pre.1 with active := { pre.1.active with waited := 0 } } (polls 2)
  pre.1.active == ⟨false,2,1⟩ &&
    good.2.map (fun e => (e.job,e.waited,e.result.recovered)) ==
      [(false,2,true),(true,1,false)] &&
    bad.2.map Publication.job == [false,false] &&
    (pre.2 ++ bad.2).countP (fun e => !e.job && e.contested) == 3

private def prices : Tariff := ⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩

private def row (cs : List Action) (q : Quantum) (es : List Publication) :=
  let ds := es.countP (·.tag != 0)
  let changes := (es.zip es.tail).countP (fun p => p.1.job != p.2.job)
  let peak := (es.map Publication.waited).foldl max 0
  let limits := es.countP (·.waited == 2)
  let os := es.map Publication.result
  let rs := os.flatMap Outcome.reports
  let scheduler := cs.length + es.length + 3 * ds + 4 * changes +
    (if q == .fair then 2 * ds else 0)
  -- The rolling tariff includes one setup. Charge the second selector too.
  let total := prices.total .rolling os + prices.calls.setup + scheduler
  [ds, changes, peak, limits, rs.countP (·.work == .check), rs.countP (·.work == .reuse),
    words os, scheduler, total]

private def rows (cs : List Action) (fault : Option Nat) :=
  choices.map fun q => row cs q (run (bank fault) q {} cs).2

-- Dispatches, switches, peak, waits at two, checks, reuses, body words,
-- scheduling charge and all-in modeled charge. Rows follow choices.
#guard rows late none == [
  [5,2,1,0,2,17,19,39,438], [3,1,1,0,2,17,19,29,428],
  [2,1,1,0,2,17,19,26,425], [2,1,1,0,2,17,19,30,429]]
#guard rows late (some 3) == [
  [5,2,1,0,2,17,35,39,630], [3,1,1,0,2,17,35,29,620],
  [2,1,1,0,2,17,35,26,617], [2,1,1,0,2,17,35,30,621]]
#guard rows full none == [
  [32,23,1,0,2,44,46,284,1628], [16,11,2,9,2,44,46,188,1532],
  [13,11,2,9,2,44,46,179,1523], [15,13,2,7,2,44,46,223,1567]]
#guard rows full (some 15) == [
  [32,23,1,0,2,44,62,284,1820], [16,11,2,9,2,44,62,188,1724],
  [13,11,2,9,2,44,62,179,1715], [15,13,2,7,2,44,62,223,1759]]

def check : IO Unit := do
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  unless Recompile.Mask.fromBits bits == some mask do throw (IO.userError "lift")
  for (cs,n,m) in [(late,4,1),(full,16,16)] do
    for fault in [none, some (n-1)] do
      for q in choices do
        let (s,es) := run (bank fault) q {} cs
        unless s.drained && s.a.cursor == n && s.b.cursor == m && es.length == n+m do
          throw (IO.userError "incomplete")
        let mut a := 0
        let mut b := 0
        let mut waitA := 0
        let mut waitB := 0
        for e in es do
          let i := if e.job then b else a
          let k := a+b
          let releasedA := if n == 4 then 4 else if k < 12 then 8 else 16
          let releasedB := if m == 1 then (if k < 3 then 0 else 1)
            else if k < 5 then 0 else if k < 12 then 4 else if k < 28 then 12 else 16
          waitA := if e.job && a < releasedA then waitA + 1 else 0
          waitB := if !e.job && b < releasedB then waitB + 1 else 0
          unless e.ordinal == i && i < (if e.job then releasedB else releasedA) &&
              e.waited == max waitA waitB && e.waited ≤ 2 &&
              e.result.recovered == (!e.job && fault == some i) do
            throw (IO.userError "FIFO, wait or retry")
          let mut total := 0
          for x in ((samples e.job).drop i).take 8 do
            let some (.inl (.ok (.int v))) := AxiomVM.runEncoded 3 6 [.int x] bits
              | throw (IO.userError "VM")
            unless v == (if x ≤ 6 then 1 else 0) do throw (IO.userError "signed")
            total := total + v.toNat
          unless e.result.published == [total] do throw (IO.userError "publication")
          if e.job then b := b + 1 else a := a + 1
        IO.println s!"{n+m} {fault} {repr q} {row cs q es}"

end RecompileRV64FairTests

def main : IO Unit := RecompileRV64FairTests.check
