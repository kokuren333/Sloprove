import AxiomProofs.RecompileMax8Winner

open Recompile.Max8 Recompile.Max8.Winner AxiomProofs.Recompile.Max8.Winner

namespace RecompileMax8WinnerTests

def stream : Array Int32 := #[6,7,8,0,-1,5,2,3,4,1,0,9,8,7,6,5,4,3,2,1]
def starts := [0,1,3,11,12]
def small : Grant := ⟨⟨1,3,6,2⟩,1,1⟩
def cold := replace stream
#guard trace cold starts == [some 8,some 8,some 5,some 9,some 8]
#guard trace cold [0,13,1,9,10,2,3] == [some 8,none,some 8,some 9,some 9,some 8,some 5]
#guard step (replace #[]) 0 full == none
#guard step (replace #[1,2,3,4,5,6,7]) 0 full == none
#guard (advance (advance cold 0 full) (2^64-1) full).isNone

-- Same extremes as RecompileMax8Select. The baseline must expire at the first tie.
def edges : Array Int32 :=
  #[Int32.maxValue,Int32.maxValue,Int32.minValue,-6,-5,-4,-3,-2,-1,Int32.minValue]
def old := AxiomProofs.Recompile.Max8.Select.advance (Select.replace edges) 0 ⟨9,3,42,2⟩
#guard Select.choose old 1 9 == .expired && Select.step old 1 ⟨9,3,6,2⟩ == none

def first := advance (replace edges) 0 full
def second := advance first 1 small
def peak : Point := ⟨1,2147483647⟩
#guard first.map Entry.point == some peak && choose first 1 == .reuse peak
#guard second.map Entry.point == some peak && choose second 2 == .expired
#guard trace (replace edges) [0,1,2] == [some 2147483647,some 2147483647,some (-1)]
#guard step second 2 full == some ⟨8,-1⟩
def denied := advance second 2 { full with fuel := 41 }
#guard denied.isNone && step denied 2 small == none && step denied 2 full == some ⟨8,-1⟩
#guard step second 2 { full with reads := 7 } == none
#guard step second 2 { full with comparisons := 6 } == none
#guard step second 2 { full with slots := 2 } == none
#guard step second 2 { full with live := 1 } == none
#guard step second 2 { full with entries := 0 } == none
#guard step first 1 { small with fuel := 5 } == none
#guard step first 1 { small with reads := 0 } == none
#guard step first 1 { small with comparisons := 0 } == none
#guard step first 1 { small with slots := 2 } == none
#guard step first 1 { small with live := 1 } == none
#guard step first 1 { small with entries := 0 } == none

-- Cold reset on gap, repeat, reverse, invalid range and stream replacement.
#guard choose first 2 == .fresh && step first 2 small == none
#guard choose second 1 == .fresh && choose second 0 == .fresh
#guard (advance second 3 full).isNone && step (advance second 3 full) 2 small == none
def changed := replace (Array.replicate edges.size Int32.minValue)
#guard step changed 1 small == none && step changed 1 full == some ⟨8,-2147483648⟩
def tie := advance (replace #[0,7,0,0,0,0,0,0,7,0]) 0 full
#guard step tie 1 small == some ⟨8,7⟩ && step (advance tie 1 small) 2 small == some ⟨8,7⟩

-- Independent oracle searches backward for the first occurrence of the reference maximum.
def expected (xs : Array Int32) (s : Nat) : Option Point := do
  let v ← referenceAt xs s
  let j ← (List.range 8).reverse.find? fun j => xs[s+j]?.map Int32.toInt == some v
  return ⟨s+j,v⟩

def checkTies : IO Unit := do
  let mut hits := 0
  let mut baselineHits := 0
  for mask in [:1024] do
    let xs := ((List.range 10).map fun i =>
      if mask.testBit i then Int32.maxValue else Int32.minValue).toArray
    let mut cache := replace xs
    let mut baseline := Select.replace xs
    for s in [:3] do
      let want := match s, expected xs (s-1) with
        | 0, _ => Route.fresh
        | _, some p => if s ≤ p.index then .reuse p else .expired
        | _, none => .reject
      let path := choose cache s
      let hit := match want with | .reuse _ => true | _ => false
      if hit then hits := hits + 1
      if let .reuse _ := Select.choose baseline s 9 then
        unless hit do throw (IO.userError "lost a conservative hit")
        baselineHits := baselineHits + 1
      baseline := AxiomProofs.Recompile.Max8.Select.advance baseline s ⟨9,3,42,2⟩
      cache := advance cache s (if hit then small else full)
      unless path == want && cache.isSome && cache.map Entry.point == expected xs s &&
          baseline.map Select.Entry.value == referenceAt xs s do
        throw (IO.userError s!"tie pattern {mask}, start {s}")
  unless hits == 2040 && baselineHits == 1016 do
    throw (IO.userError s!"unexpected hit counts {hits}, {baselineHits}")

def panel : Array Int32 := ((List.range 8200).map fun i => Int32.ofInt (Int.ofNat (i % 17) - 8)).toArray

def checkPanel (stride : Nat → Nat) (counts : Nat × Nat × Nat × Nat × Nat × Nat) : IO Unit := do
  let mut cache := replace panel
  let mut s := 0
  let mut wasReuse := false
  let mut hits := 0
  let mut expired := 0
  let mut switches := 0
  let mut reads := 0
  let mut joins := 0
  for i in [:1025] do
    if i > 0 then s := s + stride (i - 1)
    let route := choose cache s
    cache := advance cache s full
    let out := cache.map Entry.point
    unless out.isSome && out == expected panel s &&
        out.map Point.value == runVM serial 3 42 2 panel s &&
        out.map Point.value == runVM pairs 3 42 4 panel s do
      throw (IO.userError s!"Max8 winner mismatch at {s}")
    let hit := match route with | .reuse _ => true | _ => false
    if hit then hits := hits + 1
    if route == .expired then expired := expired + 1
    if hit != wasReuse then switches := switches + 1
    wasReuse := hit
    reads := reads + route.reads
    joins := joins + route.joins
  unless (hits,expired,switches,reads,joins,6*joins) == counts do
    throw (IO.userError s!"Max8 route or charge mismatch for {counts}")

end RecompileMax8WinnerTests

open RecompileMax8WinnerTests

def main : IO Unit := do
  checkTies
  checkPanel (fun _ => 1) (964,60,121,1452,1391,8346)
  checkPanel (fun _ => 8) (0,0,0,8200,7175,43050)
  for (block, switches) in [(1,964),(8,174),(64,76),(512,62)] do
    checkPanel (fun i => if i / block % 2 == 0 then 1 else 8) (482,30,switches,4826,4283,25698)
  let results := trace cold starts
  unless results == [some 8,some 8,some 5,some 9,some 8] do
    throw (IO.userError "public Max8 winner trace")
  IO.println ("{\"schema\":\"sloprove-bench-v1\",\"workload\":\"max8-v1\"," ++
    "\"variant\":\"rightmost-vm\",\"status\":\"fixture\",\"correct\":true,\"metrics\":{}," ++
    "\"starts\":" ++ toString starts ++ ",\"maxima\":" ++ toString (results.filterMap id) ++ "}")
