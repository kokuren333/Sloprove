import AxiomProofs.RecompileWasmFrame

open Recompile.Wasm Recompile.Wasm.Frame Recompile.Wasm.Zero Recompile.Wasm.Zero.Watris

namespace RecompileWasmFrameTests

def custom : Bytes := [0,16] ++ featureName
def repeated (n : Nat) : Bytes := (List.replicate n custom).flatten

#guard size? [127,12] == some (127,[12])
#guard size? [128,1,11] == some (128,[11])
#guard size? [255,127] == some (16383,[])
#guard ([[],[128],[128,0],[255,0],[128,128,1],[255,255,255,255,16]] : List Bytes).all
  (fun xs => (size? xs).isNone)

-- The two walks share 31 slots, reserving one for the data section.
#guard surrounds (preamble ++ repeated 16) (repeated 15)
#guard !surrounds (preamble ++ repeated 16) (repeated 16)
#guard surrounds (preamble ++ [1,1,0] ++ custom ++ [10,1,0]) []
#guard !surrounds (preamble ++ [2,1,0] ++ custom ++ [1,1,0]) []
#guard !surrounds (preamble ++ [1,1,0] ++ custom ++ [1,1,0]) []
#guard !surrounds preamble [10,1,0]
#guard !surrounds (preamble ++ [0,1,0]) []
#guard !surrounds (preamble ++ [0,15] ++ featureName) []
#guard !surrounds (preamble ++ [12,1,3,10,1,0]) []
#guard ([ [1], [1,128], [1,2,0], [1,255,127,0], [11,1,0], [12,1,3],
          [4,1,0], [9,1,0], [13,1,0], [128,0] ] : List Bytes).all
  (fun xs => !surrounds (preamble ++ xs) [] && !surrounds preamble xs)

def clean : Memory := fun _ => 0
def allowed := some required

/-- Change both sides so that equality of the surrounding bytes alone
cannot reject the pair. The original proposal must still match exactly. -/
def newRefusal (input output : Bytes) : Bool :=
  propose allowed clean input == some output && !verify allowed clean input output

def pair (input output : Bytes) : Bool :=
  verify allowed clean input output &&
  !verify none clean input output &&
  !verify (some ⟨false,true,true⟩) clean input output &&
  !verify allowed (fun i => if i = 7071 then 7 else 0) input output &&
  !verify allowed clean input (output.take 2707) &&
  !verify allowed clean input (output ++ [0]) &&
  [0,2391,2392,2394,2402,2577,2633,2707].all (fun i =>
    !verify allowed clean input (output.modify i (· + 1))) &&
  (List.range 8).all (fun i =>
    newRefusal (input.modify i (· + 1)) (output.modify i (· + 1))) &&
  -- Replace the trailing custom ID by data, data count or an unknown ID.
  [11,12,255].all (fun k => newRefusal (input.set 2912 k) (output.set 2633 k)) &&
  -- One dangling byte, overrun, and an unsupported custom name.
  [72,74].all (fun n => newRefusal (input.set 2913 n) (output.set 2634 n)) &&
  newRefusal (input.set 2915 0) (output.set 2636 0)

def synthetic : Bool :=
  -- One memory and a custom section containing apparent section headers.
  let pre := preamble ++ [5,3,1,0,1,0,199,18] ++ featureName ++
    [12,1,3,11,1,0] ++ List.replicate 2353 0
  let post := [0,73] ++ featureName ++ List.replicate 57 12
  let a := List.replicate 169 11
  let b := List.replicate 56 12
  let input := source pre a b (List.replicate 272 0) post
  let output := target pre a b post
  pair input output &&
    newRefusal (input.set 14 200) (output.set 14 200) &&
    newRefusal (input.set 14 198) (output.set 14 198) &&
    newRefusal (input.set 8 11) (output.set 8 11) &&
    newRefusal (input.set 8 12) (output.set 8 12) &&
    !verify allowed clean (input.set 2392 135) output &&
    !verify allowed clean (input.set 2911 1) output

#guard synthetic

def readExact (path : System.FilePath) (size : Nat) : IO Bytes :=
  IO.FS.withFile path .read fun h => do
    let bytes ← h.read (size + 1).toUSize
    unless bytes.size == size do throw (IO.userError "unexpected file length")
    return bytes.data.toList

def readPair (dir : String) : IO (Bytes × Bytes) := do
  let root := System.FilePath.mk dir
  return (← readExact (root / "original.wasm") 2987, ← readExact (root / "pilot.wasm") 2708)

end RecompileWasmFrameTests

open RecompileWasmFrameTests

def main (args : List String) : IO Unit := do
  let dir? ← IO.getEnv "SLOPROVE_WASM_FIXTURES"
  match args with
  | [] =>
    unless synthetic do throw (IO.userError "synthetic framing controls failed")
    let some dir := dir?
      | IO.println "Synthetic checks passed. Optional Watris pair skipped."
    let (input, output) ← readPair dir
    unless pair input output && newRefusal (input.set 174 168) (output.set 174 168) do
      throw (IO.userError "Watris framing controls failed")
    IO.println "Watris framing and controls passed (2987 -> 2708 bytes)."
  | ["--check-pair", "--fresh-zero", "--no-passive-reads", "--no-index-uses"] =>
    let some dir := dir? | throw (IO.userError "SLOPROVE_WASM_FIXTURES required")
    let (input, output) ← readPair dir
    unless verify allowed clean input output do throw (IO.userError "pair refused")
    IO.println "Conditional Watris framing and memory check passed."
  | _ => throw (IO.userError "unsupported request or missing evidence")
