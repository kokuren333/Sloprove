import AxiomProofs.RecompileRV64Probe

open Recompile.RV64.Adaptive (fixture original target)
open Recompile.RV64.Predicate.Monitor
open Recompile.RV64.Predicate.Monitor.Probe
open AxiomProofs.Recompile.RV64.Predicate.Monitor.Probe

namespace RecompileRV64ProbeTests

private def prices : Tariff := ⟨⟨4,10,2,8,2,5⟩,12,2,2,1⟩
private def batch (xs : List (BitVec 32)) : Batch :=
  ⟨"1:i32:x<7".toUTF8.data.toList, xs.map fixture⟩

private def first := batch [6,6,6,6,7,7,7,7]
private def lastHit := batch [7,7,7,7,6,6,6,6]
private def misses := batch [7,7,7,7,7,6,6,6]

/-- Check incoming states against a hand schedule and results against
all eight signed inputs, including the suffix of an early stop. -/
private def compareRows (xs : List Batch) (states : List Nat) (base changes : Nat) : IO Unit := do
  let rows := history 0 xs
  unless rows.map (fun r => r.1.val) == states && rows.length == xs.length do
    throw (IO.userError "countdown mismatch")
  for (d,x) in rows do
    let bit := some (decide (4 ≤ (x.requests.filter (fun q => q.input.toInt < 7)).length))
    unless (step d x).2 == bit do throw (IO.userError "selected bit")
    for p in [Policy.early, .full] do
      unless (run p .cold x.source x.requests).2 == bit do throw (IO.userError "fixed bit")
  let early := fixedCost prices .early xs
  let full := fixedCost prices .full xs
  let total := cost prices 1 2 rows
  unless early == 1648 && full == 1824 && cost prices 0 0 rows == base &&
      (rows.map (fee 0 1)).sum == changes && total == base + 16 + 2 * changes &&
      (rows.map (credit prices .early)).sum == (1648 : Int) - base &&
      (rows.map (credit prices .full)).sum == (1824 : Int) - base do
    throw (IO.userError s!"accounting mismatch {early} {full} {total}")
  IO.println s!"early={early} full={full} selected={base} changes={changes} charged={total}"

def check : IO Unit := do
  let grouped := List.replicate 8 first ++ List.replicate 8 lastHit
  let alternating := (List.replicate 8 [first,lastHit]).flatten
  compareRows grouped [0,0,0,0,0,0,0,0,0,3,2,1,0,3,2,1] 1552 4
  compareRows alternating [0,0,3,2,1,0,3,2,1,0,3,2,1,0,3,2] 1850 7
  let rows := history 0 grouped
  unless cost prices 5 3 rows == 1644 && cost prices 5 4 rows == 1648 &&
      cost prices 5 5 rows == 1652 && cost prices 0 0 (history 0 alternating) > 1824 do
    throw (IO.userError "overhead boundary")
  let q := fixture 7
  let bad := [{q with source := original.dropLast}, {q with live := true},
    {q with fuel := 1}, {q with offer := some (target,0)},
    {q with offer := some (target.dropLast,1)}, {q with offer := some ([0x13,0x25,0x85,0],1)}]
  for d in ([0,1,2,3] : List Counter) do
    for x in (bad.map fun r => {first with requests := first.requests.set 7 r}) ++
        [{first with source := "1:i32:x<8".toUTF8.data.toList},
         {first with requests := first.requests.dropLast},
         {first with requests := q :: first.requests}] do
      let (next,bit) := step d x
      unless next == d && bit.isNone && (inspect d x).isNone &&
          cost prices 1 2 [(d,x)] == 17 && step next misses == (⟨d.val - 1, by omega⟩, some false) do
        throw (IO.userError "refusal or retry")
  let seven := batch [6,7,6,7,6,7,6,7]
  unless step 0 seven == (0,some true) && charge prices .early seven == 118 do
    throw (IO.userError "seven visits should not arm")
  let veto := {lastHit with requests := lastHit.requests.set 7 {fixture 6 with veto := true}}
  let skipped := {first with requests := first.requests.set 7 {q with veto := true}}
  for (d,x,n,words,total) in [(0,veto,3,9,148),(3,veto,2,9,130),
      (0,skipped,0,4,77),(1,skipped,0,9,132)] do
    let some a := inspect d x | throw (IO.userError "veto refused")
    unless step d x == (n,some true) && (a.events.map Event.words).sum == words &&
        cost prices 1 2 [(d,x)] == total do throw (IO.userError "veto charge or publication")
  IO.println "Break-even, 36 refusals with retry, seven visits and four veto cases passed."

end RecompileRV64ProbeTests

def main := RecompileRV64ProbeTests.check
