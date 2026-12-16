import AxiomProofs.RecompileWasmData

open Recompile.Wasm Recompile.Wasm.Data Recompile.Wasm.Zero

namespace RecompileWasmDataTests

def writes (xs : Bytes) : Option (List (Nat × Bytes)) :=
  (decode xs).map (·.map fun s => (s.offset, s.bytes))

-- Offsets use signed digits. In contrast, a length of 64 fits one digit.
#guard offset? [63,11] == some (63,[11])
#guard offset? [192,0,11] == some (64,[11])
#guard offset? [255,0,11] == some (127,[11])
#guard offset? [128,1,11] == some (128,[11])
#guard offset? [255,63,11] == some (8191,[11])
#guard ([[],[64],[127],[128],[128,0],[191,0],[128,64],[255,127],[128,192,0]] : List Bytes).all
  (fun xs => (offset? xs).isNone)
#guard writes [0] == some []
#guard writes [2,0,65,0,11,3,11,0,65,0,65,192,0,11,0] == some [(0,[11,0,65]), (64,[])]
#guard (decode [1,0,65,127,11,0]).isNone
#guard writes ([1,0,65,63,11,64] ++ List.replicate 64 255) == some [(63,List.replicate 64 255)]

def refused : List Bytes := [
  [], [0,0], [128,0], [1], [2,0,65,0,11,0],
  [1,1,1,7], [1,2,0,65,0,11,0], [1,3,65,0,11,0],
  [1,0,66,0,11,0], [1,0,65,128,64,11,0], [1,0,65,0], [1,0,65,0,0],
  [1,0,65,0,12,0], [1,0,65,0,11], [1,0,65,0,11,128], [1,0,65,0,11,128,0],
  [1,0,65,0,11,2,7], [1,0,65,0,11,1,7,8],
  [4] ++ (List.replicate 4 [0,65,0,11,0]).flatten,
  [1,0,65,0,11,145,2] ++ List.replicate 273 0]

#guard refused.all (fun xs => (decode xs).isNone)

-- Both segment sizes fit. Vary only the total vector size from 518 to 519.
def boundary (extra : Nat) : Bytes :=
  [2,0,65,0,11,144,2] ++ List.replicate 272 0 ++
  [0,65,1,11,UInt8.ofNat (233 + extra),1] ++ List.replicate (233 + extra) 1

#guard (boundary 0).length == 518 && (decode (boundary 0)).isSome
#guard (boundary 1).length == 519 && (decode (boundary 1)).isNone

def clean : Memory := fun _ => 0

/-- Cross-check each payload against its file interval on both sides. -/
def exactPair (input output : Bytes) : Bool :=
  match plans? (some required) clean input output with
  | some ([a,b,c], [x,y]) =>
    a.offset == 6560 && a.stop == 6729 && a.bytes == (input.drop 2402).take 169 &&
    b.offset == 6736 && b.stop == 6792 && b.bytes == (input.drop 2577).take 56 &&
    c.offset == 6800 && c.stop == 7072 && c.bytes == (input.drop 2640).take 272 &&
    c.bytes.all (· == 0) &&
    x.offset == a.offset && y.offset == b.offset && x.bytes == a.bytes && y.bytes == b.bytes &&
    x.bytes == (output.drop 2402).take 169 && y.bytes == (output.drop 2577).take 56
  | _ => false

def controls (input output : Bytes) : Bool :=
  let check := plans? (some required) clean
  let changed := input.set 2911 1
  exactPair input output &&
  -- Nonzero bytes are legal data. They disqualify this particular removal.
  (decode ((changed.drop 2394).take 518)).isSome && (check changed output).isNone &&
  (plans? none clean input output).isNone &&
  (plans? (some ⟨false,true,true⟩) clean input output).isNone &&
  (plans? (some ⟨true,false,true⟩) clean input output).isNone &&
  (plans? (some ⟨true,true,false⟩) clean input output).isNone &&
  (plans? (some required) (fun i => if i = 6800 then 1 else 0) input output).isNone &&
  (check (input.set 2633 1) output).isNone &&
  (check (input.set 2636 127) output).isNone &&
  (check input (output.set 2394 3)).isNone &&
  (check input (output.modify 2632 (· + 1))).isNone &&
  (check input (output ++ [0])).isNone

def synthetic : Bool :=
  let pre := Frame.preamble ++ [5,3,1,0,1,0,199,18] ++ Frame.featureName ++ List.replicate 2359 0
  let post := [0,73] ++ Frame.featureName ++ List.replicate 57 0
  let kept := [0,65,160,51,11,169,1] ++ List.replicate 169 7 ++
    [0,65,208,52,11,56] ++ List.replicate 56 11
  let input := pre ++ [11,134,4,3] ++ kept ++ [0,65,144,53,11,144,2] ++
    List.replicate 272 0 ++ post
  let output := pre ++ [11,239,1,2] ++ kept ++ post
  controls input output

#guard synthetic

def readExact (path : System.FilePath) (n : Nat) : IO Bytes :=
  IO.FS.withFile path .read fun h => do
    let bytes ← h.read (n + 1).toUSize
    unless bytes.size == n do throw (IO.userError "unexpected file length")
    return bytes.data.toList

end RecompileWasmDataTests

open RecompileWasmDataTests

def main (args : List String) : IO Unit := do
  let regression := args.isEmpty
  if regression then
    unless synthetic do throw (IO.userError "synthetic data controls failed")
  else unless args == ["--check-pair", "--fresh-zero", "--no-passive-reads", "--no-index-uses"] do
    throw (IO.userError "unsupported request or missing evidence")
  let some dir ← IO.getEnv "SLOPROVE_WASM_FIXTURES"
    | if regression then IO.println "Synthetic checks passed. Optional Watris pair skipped."
      else throw (IO.userError "SLOPROVE_WASM_FIXTURES required")
  if dir.isEmpty then throw (IO.userError "empty fixture directory")
  let root := System.FilePath.mk dir
  let input ← readExact (root / "original.wasm") 2987
  let output ← readExact (root / "pilot.wasm") 2708
  unless (if regression then controls else exactPair) input output do
    throw (IO.userError "Watris data check failed")
  IO.println "Conditional Watris check passed. Retained [6560,6729), [6736,6792). Removed [6800,7072)."
