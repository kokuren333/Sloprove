import AxiomProofs.RecompileMax8Select

open Recompile.Max8 Recompile.Max8.Select AxiomProofs.Recompile.Max8.Select

namespace RecompileMax8SelectTests

def stream : Array Int32 := #[6,7,8,0,-1,5,2,3,4,1,0,9,8,7,6,5,4,3,2,1]
def starts := [0,1,3,11,12]
def full : Budget := ⟨9,3,42,2⟩
def small : Budget := ⟨2,3,6,2⟩
def cold := replace stream
def first := advance cold 0 full
def second := advance first 1 small
def third := advance second 2 small

#guard trace full cold starts == [some 8, some 8, some 5, some 9, some 8]
#guard trace full cold [0,1,2,3,11,12,13] ==
  [some 8, some 8, some 8, some 5, some 9, some 8, none]
#guard step (replace #[]) 0 full == none
#guard step (replace #[1,2,3,4,5,6,7]) 0 full == none
#guard (advance first (2^64 - 1) full).isNone
#guard choose first 1 2 == .reuse 8 && step first 1 small == some 8
#guard step first 1 { small with fuel := 5 } == none
#guard step first 1 { small with reads := 1 } == none
#guard step first 1 { small with slots := 2 } == none
#guard step first 1 { small with live := 1 } == none
#guard choose first 1 0 == .reject
#guard step cold 0 { full with reads := 8 } == some 8
#guard step cold 0 { full with reads := 7 } == none
#guard choose third 3 9 == .expired && step third 3 full == some 5
#guard step third 3 { full with reads := 8 } == none
#guard step third 3 { full with slots := 2 } == none
#guard step third 3 { full with live := 1 } == none
def denied := advance third 3 { full with fuel := 41 }
#guard denied.isNone && step denied 4 small == none && step denied 4 full == some 9
#guard step (advance third 3 full) 4 small == some 9
#guard choose third 2 9 == .fresh && choose third 0 9 == .fresh
#guard choose third 10 9 == .fresh && step third 10 small == none
#guard step third 10 full == some 9 && step third 0 full == some 8
#guard (advance first 13 full).isNone
#guard trace full cold [0,13,1,9,10,2,3] == [some 8,none,some 8,some 9,some 9,some 8,some 5]

def edges : Array Int32 :=
  #[Int32.maxValue,Int32.maxValue,Int32.minValue,-6,-5,-4,-3,-2,-1,Int32.minValue]
#guard choose (advance (replace edges) 0 full) 1 9 == .expired
#guard trace full (replace edges) [0,1,2] == [some 2147483647,some 2147483647,some (-1)]
def changed := replace (Array.replicate stream.size Int32.minValue)
#guard step changed 1 small == none && step changed 1 full == some (-2147483648)

-- Public synthetic controls. A separate probe observes the path for test accounting.
def panel : Array Int32 := ((List.range 8200).map fun i => Int32.ofInt (Int.ofNat (i % 17) - 8)).toArray

def checkPanel (stride : Nat → Nat) (expected : Nat × Nat × Nat × Nat × Nat) : IO Unit := do
  let mut cache := replace panel
  let mut s := 0
  let mut wasReuse := false
  let mut hits := 0
  let mut expired := 0
  let mut switches := 0
  let mut reads := 0
  let mut fuel := 0
  for i in [:1025] do
    if i > 0 then s := s + stride (i - 1)
    let r := choose cache s full.reads
    cache := advance cache s full
    let out := cache.map Entry.value
    unless out.isSome && out == referenceAt panel s &&
        out == runVM serial 3 42 2 panel s && out == runVM pairs 3 42 4 panel s do
      throw (IO.userError s!"Max8 mismatch at {s}")
    let reused := match r with | .reuse _ => true | _ => false
    if reused then hits := hits + 1
    if r == .expired then expired := expired + 1
    if wasReuse != reused then switches := switches + 1
    wasReuse := reused
    reads := reads + r.probes + r.inputs
    fuel := fuel + r.fuel
  unless (hits, expired, switches, reads, fuel) == expected do
    throw (IO.userError s!"unexpected routes or charges for {expected}")

end RecompileMax8SelectTests

open RecompileMax8SelectTests

def main : IO Unit := do
  checkPanel (fun _ => 1) (964,60,121,2476,8346)
  checkPanel (fun _ => 8) (0,0,0,8200,43050)
  for (block, switches) in [(1,964),(8,174),(64,76),(512,62)] do
    checkPanel (fun i => if i / block % 2 == 0 then 1 else 8) (482,30,switches,5338,25698)
  let results := trace full cold starts
  unless results == [some 8,some 8,some 5,some 9,some 8] do
    throw (IO.userError "public Max8 trace")
  IO.println ("{\"schema\":\"sloprove-bench-v1\",\"workload\":\"max8-v1\"," ++
    "\"variant\":\"stride-vm\",\"status\":\"fixture\",\"correct\":true,\"metrics\":{}," ++
    "\"starts\":" ++ toString starts ++ ",\"maxima\":" ++ toString (results.filterMap id) ++ "}")
