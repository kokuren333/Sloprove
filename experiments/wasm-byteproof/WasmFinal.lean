import Std

namespace WasmFinal

inductive Form where
  | ref | opt | wrong | larger
  deriving DecidableEq, Repr

def headerBytes : List UInt8 :=
  [0,97,115,109,1,0,0,0, 1,6,1,96,1,127,1,127, 3,2,1,0, 7,5,1,1,102,0,0]

def body : Form → List UInt8
  | .ref => [0,32,0,32,0,108,65,1,113,11]
  | .opt => [0,32,0,65,1,113,11]
  | .wrong => [0,32,0,65,0,113,11]
  | .larger => [0,32,0,32,0,108,65,1,113,1,11]

def bytes (f : Form) : List UInt8 :=
  headerBytes ++ [10, UInt8.ofNat ((body f).length + 2), 1, UInt8.ofNat (body f).length] ++ body f

def decode (raw : List UInt8) : Option Form :=
  if raw = bytes .ref then some .ref
  else if raw = bytes .opt then some .opt
  else if raw = bytes .wrong then some .wrong
  else if raw = bytes .larger then some .larger
  else none

abbrev I32 := BitVec 32

-- Interpreter for the exact byte sequences selected by the whole-module recognizer.
-- The local count, instruction immediates and final end are part of the match.
def run (bytes : List UInt8) (x : I32) : Option I32 :=
  let rec step : List UInt8 → List I32 → Option I32
    | [11], [v] => some v
    | 32 :: 0 :: tail, stack => step tail (x :: stack)
    | 65 :: 0 :: tail, stack => step tail (0 :: stack)
    | 65 :: 1 :: tail, stack => step tail (1 :: stack)
    | 108 :: tail, v :: w :: stack => step tail ((w * v) :: stack)
    | 113 :: tail, v :: w :: stack => step tail ((w &&& v) :: stack)
    | 1 :: tail, stack => step tail stack
    | _, _ => none
  match bytes with
  | 0 :: code => step code []
  | _ => none

def semantics (raw : List UInt8) (x : I32) : Option I32 :=
  (decode raw).bind fun f => run (body f) x

theorem decode_exact {raw : List UInt8} {f : Form} (h : decode raw = some f) :
    raw = bytes f := by
  unfold decode at h
  repeat' first | split at h
  all_goals simp_all

theorem parity (x : I32) : (x * x) &&& 1 = x &&& 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_mul]
  change ((x.toNat * x.toNat) % 4294967296) &&& 1 = x.toNat &&& 1
  simp only [Nat.and_one_is_mod]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4294967296), Nat.mul_mod]
  have h : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem optimized_all_inputs (x : I32) :
    semantics (bytes .ref) x = semantics (bytes .opt) x := by
  change some ((x * x) &&& 1) = some (x &&& 1)
  rw [parity]

theorem larger_all_inputs (x : I32) :
    semantics (bytes .ref) x = semantics (bytes .larger) x := rfl

theorem wrong_at_one :
    semantics (bytes .ref) 1 ≠ semantics (bytes .wrong) 1 := by decide

inductive Verdict where
  | equivalent | counterexample | unsupported
  deriving DecidableEq, Repr

def verify (reference candidate : List UInt8) : Verdict :=
  match decode reference, decode candidate with
  | some .ref, some .ref => .equivalent
  | some .ref, some .opt => .equivalent
  | some .ref, some .larger => .equivalent
  | some .ref, some .wrong => .counterexample
  | _, _ => .unsupported

theorem equivalent_sound (reference candidate : List UInt8)
    (h : verify reference candidate = .equivalent) (x : I32) :
    ∃ v : I32, semantics reference x = some v ∧ semantics candidate x = some v := by
  unfold verify at h
  split at h
  next hr hc =>
    rw [decode_exact hr, decode_exact hc]
    exact ⟨(x * x) &&& 1, rfl, rfl⟩
  next hr hc =>
    rw [decode_exact hr, decode_exact hc, ← optimized_all_inputs]
    exact ⟨(x * x) &&& 1, rfl, rfl⟩
  next hr hc =>
    rw [decode_exact hr, decode_exact hc]
    exact ⟨(x * x) &&& 1, rfl, rfl⟩
  all_goals cases h

theorem counterexample_sound (reference candidate : List UInt8)
    (h : verify reference candidate = .counterexample) :
    semantics reference 1 = some 1 ∧ semantics candidate 1 = some 0 := by
  unfold verify at h
  split at h
  next => cases h
  next => cases h
  next => cases h
  next hr hc =>
    rw [decode_exact hr, decode_exact hc]
    exact ⟨rfl, rfl⟩
  next => cases h

example : verify (bytes .ref) (bytes .opt ++ [0]) = .unsupported := by decide
example : verify (bytes .ref) ((bytes .opt).dropLast) = .unsupported := by decide

#print axioms equivalent_sound
#print axioms counterexample_sound
#print axioms decode_exact

end WasmFinal

def main (args : List String) : IO UInt32 := do
  let [refPath, candPath] := args | IO.eprintln "usage: WasmFinal.lean REFERENCE.wasm CANDIDATE.wasm"; return 64
  let ref ← IO.FS.readBinFile refPath
  let cand ← IO.FS.readBinFile candPath
  match WasmFinal.verify ref.data.toList cand.data.toList with
  | .equivalent =>
    IO.println "ACCEPTED: exact recognized bytes; equivalent for all 2^32 i32 inputs in the Lean model"
    return 0
  | .counterexample =>
    IO.println "REJECTED: x=1 gives reference=1, candidate=0 in the Lean model"
    return 1
  | .unsupported =>
    IO.println "UNSUPPORTED: expected reference bytes on the left and an admitted candidate on the right"
    return 2
