import AxiomProofs.RecompileMax8Update

open Recompile.Max8 Recompile.Max8.Winner Recompile.Max8.Update
open AxiomProofs.Recompile.Max8.Winner AxiomProofs.Recompile.Max8.Update

namespace RecompileMax8UpdateTests

def stream : Array Int32 := #[6,7,8,0,-1,5,2,3,4,1,0,9,8,7,6,5,4,3,2,1]
def starts := [0,1,3,11,12]
def cold : State := ⟨stream, replace stream⟩
def seed : State := ⟨stream, advance cold.cache 0 full⟩
def small : Grant := ⟨⟨1,3,6,2⟩,1,1⟩

-- Each row begins from the same certified point (2,8). Inspect the route before execution.
def trial (i : Nat) (v : Int32) (b : Grant) : Option (Route × Option Point) := do
  let st ← edit seed i v
  return (choose st.cache 1, (advance st.cache 1 b).map Entry.point)

#guard trial 8 12 small == some (.reuse ⟨2,8⟩, some ⟨8,12⟩)
#guard trial 4 12 full == some (.fresh, some ⟨4,12⟩)
#guard trial 2 (-10) full == some (.fresh, some ⟨1,7⟩)
#guard trial 7 8 full == some (.fresh, some ⟨7,8⟩)
#guard trial 4 12 {full with fuel := 41} == some (.fresh, none)
#guard trial 0 6 small == some (.fresh, none)
#guard trial 4 12 {full with reads := 7} == some (.fresh, none)
#guard trial 8 12 {small with fuel := 5} == some (.reuse ⟨2,8⟩, none)
#guard trial 20 12 full == none && trial (2^64-1) 12 full == none
#guard (edit ⟨#[],none⟩ 0 0).isNone

-- A winner-only edit check would preserve the old point on both edits.
-- The first breaks the value, the second breaks only the rightmost index.
def stale (i : Nat) (v : Int32) : Option Point := do
  let old ← seed.cache
  let st ← edit seed i v
  appendVM st.samples old.point 8

#guard stale 4 12 == some ⟨2,8⟩ && stale 7 8 == some ⟨2,8⟩
#guard replay cold [.query 0,.write 4 12,.write 8 10,.query 1] ==
  [.answer (some 8),.updated,.updated,.answer (some 12)]
#guard replay cold [.query 9,.query 13,
    .write 19 Int32.maxValue,.query 12,.write 20 5,.query 0] ==
  [.answer (some 9),.answer none,
   .updated,.answer (some 2147483647),.invalidWrite]

def retry : Bool := Id.run do
  let some st := edit seed 4 12 | return false
  let denied := advance st.cache 1 {full with fuel := 41}
  return denied.isNone && step denied 1 small == none && step denied 1 full == some ⟨4,12⟩
#guard retry

-- Rebuild by index independently of Array.set. Search backward for the rightmost maximum.
def expected (xs : Array Int32) (s : Nat) : Option Point := do
  let v ← referenceAt xs s
  let j ← (List.range 8).reverse.find? fun j => xs[s+j]?.map Int32.toInt == some v
  return ⟨s+j,v⟩

def sweep : IO Unit := do
  let mut hits := 0
  let mut expired := 0
  let mut fresh := 0
  let mut rejected := 0
  for start in [:13] do
    let prior := advance cold.cache start full
    let some p := expected stream start | throw (IO.userError "missing seed")
    for i in [:stream.size] do
      for v in [Int32.minValue, Int32.maxValue, (8 : Int32)] do
        let some st := edit ⟨stream,prior⟩ i v | throw (IO.userError "valid edit rejected")
        let xs := ((List.range stream.size).map fun j =>
          if j == i then v else stream[j]?.getD 0).toArray
        let overlap := (List.range 8).any fun j => start + j == i
        let s := start + 1
        let want := if s + 8 > xs.size then Route.reject else if overlap then .fresh
          else if p.index == start then .expired else .reuse p
        let path := choose st.cache s
        match path with
        | .reuse _ => hits := hits + 1
        | .expired => expired := expired + 1
        | .fresh => fresh := fresh + 1
        | .reject => rejected := rejected + 1
        let out := (advance st.cache s full).map Entry.point
        unless st.samples == xs && st.cache.isNone == overlap &&
            st.cache.map Entry.point == (if overlap then none else some p) &&
            path == want && out == expected xs s &&
            out.map Point.value == runVM serial 3 42 2 xs s &&
            step st.cache s small == (if path == .reuse p then out else none) do
          throw (IO.userError s!"window {start}, edit {i}, value {v}")
  unless (hits,expired,fresh,rejected) == (360,72,288,60) do
    throw (IO.userError s!"routes {hits} {expired} {fresh} {rejected}")

end RecompileMax8UpdateTests

open RecompileMax8UpdateTests

def main : IO Unit := do
  sweep
  let replies := replay cold (starts.map Event.query)
  let maxima := replies.filterMap fun r => match r with | .answer x => x | _ => none
  unless maxima == [8,8,5,9,8] && replies == maxima.map (fun x => .answer (some x)) do
    throw (IO.userError "public Max8 fixture")
  IO.println ("{\"schema\":\"sloprove-bench-v1\",\"workload\":\"max8-v1\"," ++
    "\"variant\":\"point-update-vm\",\"status\":\"fixture\",\"correct\":true,\"metrics\":{}," ++
    "\"starts\":" ++ toString starts ++ ",\"maxima\":" ++ toString maxima ++ "}")
