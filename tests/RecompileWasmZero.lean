import AxiomProofs.RecompileWasmZero

open Recompile.Wasm Recompile.Wasm.Zero Recompile.Wasm.Zero.Watris

namespace RecompileWasmZeroTests

def clean : Memory := fun _ => 0
def dirty (i : Nat) : Memory := fun j => if j = i then 7 else 0

def observe (i : Nat) : Outcome → Bool × UInt8
  | .done m => (true, m i)
  | .trap m => (false, m i)

def z : Segment := ⟨6800, [0]⟩
def earlier : Segment := ⟨6799, [3, 5]⟩

-- Counterexamples use explicit observations, independently of the checker.
theorem dirty_host :
    observe 6800 (initMemory 65536 [z] (dirty 6800)) ≠
    observe 6800 (initMemory 65536 [] (dirty 6800)) := by decide

theorem prior_write :
    observe 6800 (initMemory 65536 [earlier, z] clean) ≠
    observe 6800 (initMemory 65536 [earlier] clean) := by decide

theorem lost_trap :
    observe 6799 (initMemory 6800 [⟨6799,[3]⟩, z] clean) = (false, 3) ∧
    observe 6799 (initMemory 6800 [⟨6799,[3]⟩] clean) = (true, 3) := by decide

theorem nonzero_payload :
    observe 6800 (initMemory 65536 [⟨6800,[9]⟩] clean) ≠
    observe 6800 (initMemory 65536 [] clean) := by decide

-- After active initialization the entries are empty, but the indices still exist.
theorem lost_index :
    ([[],[],[]] : List Bytes)[2]? = some [] ∧
    ([[],[]] : List Bytes)[2]? = none := by decide

-- Removing the first (dropped active) entry retargets an unchanged passive read.
theorem shifted_passive :
    ([[],[7],[9]] : List Bytes)[1]? = some [7] ∧
    ([[7],[9]] : List Bytes)[1]? = some [9] := by decide

def allowed := some required
#guard check allowed 6801 clean [⟨6799,[5]⟩] z
#guard check allowed 6802 clean [⟨6801,[6]⟩] z
#guard !check allowed 6800 clean [] z
#guard !check allowed 65536 clean [earlier] z
#guard !check allowed 65536 clean [⟨6800,[0]⟩] z
#guard !check allowed 65536 clean [⟨65536,[0]⟩] z
#guard !check allowed 65536 clean [] ⟨2^32 - 1,[0,0]⟩
#guard !check allowed 65536 clean [] ⟨65537,[]⟩
#guard check allowed 65536 clean [⟨6801,[]⟩] ⟨6800,[0,0]⟩
#guard observe 6800 (initMemory 6801 [z, ⟨6800,[4]⟩, ⟨6801,[1]⟩] clean) == (false, 4)

def allZero : Bytes := List.replicate 272 0

/-- Check the fixed frame with arbitrary surrounding bytes and retained payloads.
This is a data witness, so no synthetic module is loaded or executed. -/
def checkPair (input output : Bytes) : Bool :=
  propose allowed clean input == some output &&
  [6728,6791,6799,7072].all (fun i => propose allowed (dirty i) input == some output) &&
  [6800,6936,7071].all (fun i => (propose allowed (dirty i) input).isNone) &&
  [none, some ⟨false,true,true⟩, some ⟨true,false,true⟩, some ⟨true,true,false⟩].all
    (fun f => (propose f clean input).isNone) &&
  (propose allowed clean (input.take 2986)).isNone &&
  (propose allowed clean (input ++ [0])).isNone &&
  -- Mutate each header byte and both ends and the middle of the omitted payload.
  ([2391,2392,2393,2394] ++ List.range' 2395 7 ++ List.range' 2571 6 ++
    List.range' 2633 7 ++ [2640,2776,2911]).all (fun i =>
      (propose allowed clean (input.set i 255)).isNone) &&
  -- A supplied result with a changed retained byte, header or tail must fail comparison.
  [0,2392,2394,2402,2577,2633,2707].all (fun i =>
    propose allowed clean input != some (output.modify i (· + 1)))

def synthetic : Bool :=
  let pre := List.replicate 2391 31
  let post := List.replicate 75 32
  let a := List.replicate 169 33
  let b := List.replicate 56 34
  checkPair (source pre a b allZero post) (target pre a b post) &&
    (List.range 272).all (fun j =>
      !check allowed 65536 (dirty (6800 + j)) (prior a b) (last allZero) &&
      !check allowed 65536 clean (prior a b) (last (allZero.set j 1))) &&
    observe 6800 (initMemory 65536 (prior a b ++ [last allZero]) (dirty 6800)) == (true, 0) &&
    observe 6800 (initMemory 65536 (prior a b) (dirty 6800)) == (true, 7) &&
    !check allowed 7071 clean (prior a b) (last allZero) &&
    check allowed 7072 clean (prior a b) (last allZero)

#guard synthetic

def readExact (path : System.FilePath) (size : Nat) : IO Bytes := do
  IO.FS.withFile path .read fun h => do
    let data ← h.read (size + 1).toUSize
    unless data.size == size do throw (IO.userError "unexpected fixture length")
    return data.data.toList

end RecompileWasmZeroTests

open RecompileWasmZeroTests

def main : IO Unit := do
  unless synthetic do throw (IO.userError "data witness controls failed")
  let some dir ← IO.getEnv "SLOPROVE_WASM_FIXTURES"
    | IO.println "Synthetic checks passed. Optional Watris pair skipped."
  let root := System.FilePath.mk dir
  let input ← readExact (root / "original.wasm") 2987
  let output ← readExact (root / "pilot.wasm") 2708
  unless checkPair input output do throw (IO.userError "Watris pair check failed")
  IO.println "Watris data witness and controls passed (2987 -> 2708 bytes)."
