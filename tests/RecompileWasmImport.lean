import AxiomProofs.RecompileWasmImport

open Recompile.Wasm Recompile.Wasm.Import Recompile.Wasm.Zero Recompile.Wasm.Zero.Watris

namespace RecompileWasmImportTests

-- Six synthetic env fields. No game code or data is needed.
def entry (field : Bytes) : Bytes :=
  [3,101,110,118,UInt8.ofNat field.length] ++ field ++ [0,0]

def vector : Bytes :=
  [7] ++ (List.replicate 3 (entry [97,98,99,100])).flatten ++
    (List.replicate 2 (entry [97,98,99,100,101])).flatten ++ entry [97,98,99,100] ++
    [3,101,110,118,6,109,101,109,111,114,121,2,1,1,1]

#guard vector.length == 84 && decode vector == some 1
#guard (List.range 84).all fun i => (decode (vector.take i)).isNone
#guard (decode (vector ++ [0])).isNone
-- Preserve total length while moving the end of the last entry one byte earlier.
#guard (decode (vector.take 62 ++ [3,97,98,99] ++ vector.drop 67 ++ [0])).isNone
#guard (function? (entry [2,1,1,1])).isSome
#guard (function? (entry [128])).isNone
#guard (function? [3,101,110,118,5,97,0,1]).isNone

def clean : Memory := fun _ => 0

def exactPair (input output : Bytes) : Bool :=
  match plans? (some required) clean input output with
  | some (pages, [a,b,c], [x,y]) =>
    pages == 1 && capacity pages == 65536 && minimum? output == some pages &&
    [a,b,c,x,y].all (fun s => s.stop ≤ capacity pages) &&
    [a,b,c].map (fun s => (s.offset, s.stop)) == [(6560,6729),(6736,6792),(6800,7072)] &&
    x.offset == a.offset && y.offset == b.offset && x.bytes == a.bytes && y.bytes == b.bytes
  | _ => false

/-- Preserve data acceptance to isolate the extra import check. -/
def refused (input output : Bytes) : Bool :=
  (Data.plans? (some required) clean input output).isSome &&
  (minimum? input).isNone && (minimum? output).isNone &&
  (plans? (some required) clean input output).isNone

-- The false descriptor is part of an ASCII field, while the real minimum is zero.
def decoy (file : Bytes) : Bytes :=
  file.take 54 ++ [2,1,1,1] ++ (file.set 130 0).drop 58

def controls (input output : Bytes) : Bool :=
  let edits : List (Nat × UInt8) := [
    (9,122), -- type payload swallows all of section 2
    (48,6), (53,7), (58,2), (59,128), -- count, name length, kind, index
    (120,10), -- the final field name now contains the entire descriptor
    (117,0), (121,0), (128,0), -- env, memory, kind
    (129,0), (129,3), (129,5), (129,9), -- no max, shared, memory64, custom page
    (130,0), (130,2), (131,0), (131,2)]
  exactPair input output &&
  edits.all (fun (i,v) => refused (input.set i v) (output.set i v)) &&
  ((decoy input).drop 54).take 4 == [2,1,1,1] &&
  refused (decoy input) (decoy output) &&
  (minimum? (input.take 131)).isNone &&
  (plans? (some required) clean input (output.set 130 0)).isNone &&
  (plans? (some required) clean input (output.modify 2402 (· + 1))).isNone &&
  (plans? none clean input output).isNone &&
  (plans? (some ⟨false,true,true⟩) clean input output).isNone &&
  (plans? (some ⟨true,false,true⟩) clean input output).isNone &&
  (plans? (some ⟨true,true,false⟩) clean input output).isNone &&
  (plans? (some required) (fun i => if i = 7071 then 1 else 0) input output).isNone

def synthetic : Bool :=
  let pre := Frame.preamble ++ [1,36] ++ List.replicate 36 0 ++ [2,84] ++ vector ++
    [0,208,17] ++ Frame.featureName ++ List.replicate 2240 0
  let post := [0,73] ++ Frame.featureName ++ List.replicate 57 0
  let a := List.replicate 169 8
  let b := List.replicate 56 9
  controls (source pre a b (List.replicate 272 0) post) (target pre a b post)

#guard synthetic

def readExact (path : System.FilePath) (n : Nat) : IO Bytes :=
  IO.FS.withFile path .read fun h => do
    let bytes ← h.read (n + 1).toUSize
    unless bytes.size == n do throw (IO.userError "unexpected file length")
    return bytes.data.toList

end RecompileWasmImportTests

open RecompileWasmImportTests

def main (args : List String) : IO Unit := do
  let regression := args.isEmpty
  if regression then
    unless synthetic do throw (IO.userError "synthetic import controls failed")
  else unless args == ["--check-pair", "--fresh-zero", "--no-passive-reads", "--no-index-uses",
                        "--compatible-memory", "--exclusive-initialization"] do
    throw (IO.userError "unsupported request or missing evidence")
  let some dir ← IO.getEnv "SLOPROVE_WASM_FIXTURES"
    | if regression then IO.println "Synthetic checks passed. Optional Watris pair skipped."
      else throw (IO.userError "SLOPROVE_WASM_FIXTURES required")
  if dir.isEmpty then throw (IO.userError "empty fixture directory")
  let root := System.FilePath.mk dir
  let input ← readExact (root / "original.wasm") 2987
  let output ← readExact (root / "pilot.wasm") 2708
  unless (if regression then controls else exactPair) input output do
    throw (IO.userError "Watris import check failed")
  IO.println "Conditional Watris check passed. Memory 0 declares one page. All writes fit."
