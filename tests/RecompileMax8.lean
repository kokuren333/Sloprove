import AxiomProofs.RecompileMax8

open Recompile.Max8 Recompile.Pareto

namespace RecompileMax8Tests

def stream : Array Int32 := #[6,7,8,0,-1,5,2,3,4,1,0,9,8,7,6,5,4,3,2,1]
def starts := [0,1,3,11,12]
def expected : List Int := [8,8,5,9,8]

def agrees (xs : Array Int32) (s : Nat) (out : Option Int) : Bool :=
  referenceAt xs s == out && checked xs s == out &&
  runVM serial 3 42 2 xs s == out && runVM pairs 3 42 4 xs s == out

#guard starts.mapM (checked stream) == some expected
#guard (List.range 13).mapM (checked stream) == some [8,8,8,5,9,9,9,9,9,9,9,9,8]
#guard agrees stream 13 none && agrees #[] 0 none && agrees #[1,2,3,4,5,6,7] 0 none
#guard agrees stream (2^64 - 1) none
#guard agrees #[-7,-3,-9,-6,-1,-8,-4,-5] 0 (some (-1))
#guard agrees (Array.replicate 8 Int32.minValue) 0 (some (-2147483648))

-- Expire one of two maxima, then the last. The remaining samples are all negative.
def edges : Array Int32 :=
  #[Int32.maxValue,Int32.maxValue,Int32.minValue,-6,-5,-4,-3,-2,-1,Int32.minValue]
#guard agrees edges 0 (some 2147483647) && agrees edges 1 (some 2147483647)
#guard agrees edges 2 (some (-1))
#guard agrees stream 2 (some 8) && agrees stream 3 (some 5)

-- Repeating offset six passes start zero but misses the new nine at start four.
def missing : Plan := .read 0
def stale : Plan :=
  .join (.join (.join (.read 0) (.read 1)) (.join (.read 2) (.read 3)))
        (.join (.join (.read 4) (.read 5)) (.join (.read 6) (.read 6)))
#guard (window stream 0).map stale.eval == some 8
#guard (window stream 4).map stale.eval == some 5 && checked stream 4 == some 9
#guard runVM stale 3 42 4 stream 0 == none && runVM missing 3 42 4 stream 0 == none
#guard runVM pairs 2 42 4 stream 0 == none && runVM pairs 3 41 4 stream 0 == none
#guard runVM pairs 3 42 3 stream 0 == none && runVM serial 3 42 2 stream 0 == some 8

def skew : Plan :=
  .join (.read 0) (.join (.read 1) (.join (.read 2) (.join (.read 3)
    (.join (.read 4) (.join (.read 5) (.join (.read 6) (.read 7)))))))

def offers := [missing,stale,skew,serial,pairs,pairs]
#guard fits skew 3 42 8 && skew.depth == 7 && skew.peak == 8
#guard frontier (offlineCost 8) offers == [serial,pairs,pairs]
#guard frontier (offlineCost 2) offers == [serial]
#guard first? (offlineCost 1) offers == none && first? (offlineCost 8) [missing,stale] == none

end RecompileMax8Tests

open RecompileMax8Tests

def main : IO Unit := do
  for s in List.range 13 do
    unless agrees stream s (referenceAt stream s) do throw (IO.userError "public window")
  for i in List.range 8 do
    let xs := (Array.replicate 8 Int32.minValue).setIfInBounds i Int32.maxValue
    unless agrees xs 0 (some 2147483647) do throw (IO.userError "unique maximum")
  unless agrees stream 13 none && agrees edges 2 (some (-1)) do
    throw (IO.userError "rejection or expiration")
  let some results := starts.mapM (runVM pairs 3 42 4 stream)
    | throw (IO.userError "VM refusal")
  unless results == expected do throw (IO.userError "public maxima")
  IO.println ("{\"schema\":\"sloprove-bench-v1\",\"workload\":\"max8-v1\"," ++
    "\"variant\":\"balanced-vm\",\"status\":\"fixture\",\"correct\":true,\"metrics\":{}," ++
    "\"starts\":" ++ toString starts ++ ",\"maxima\":" ++ toString results ++ "}")
