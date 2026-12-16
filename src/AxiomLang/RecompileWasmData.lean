import AxiomLang.RecompileWasmFrame

/-! Restricted data vectors for the Watris certificate. The decoder reads
the vector contents independently of the proposed segment boundaries. -/

namespace Recompile.Wasm.Data

open Recompile.Wasm.Zero

/-- Minimal, nonnegative signed LEB32 with at most two digits.
64 through 127 require a zero high digit to keep the sign clear. -/
def offset? : Bytes → Option (Nat × Bytes)
  | [] => none
  | x :: xs =>
    if x.toNat < 64 then some (x.toNat, xs)
    else match xs with
    | [] => none
    | y :: rest =>
      let n := x.toNat - 128 + 128 * y.toNat
      if 128 ≤ x.toNat ∧ y.toNat < 64 ∧ 64 ≤ n then some (n, rest)
      else none

/-- Flag zero, i32.const, signed immediate, end, unsigned payload length. -/
def header? : Bytes → Option (Nat × Nat × Bytes)
  | flag :: op :: xs =>
    if flag = 0 ∧ op = 65 then
      match offset? xs with
      | some (addr, endOp :: tail) =>
        if endOp = 11 then
          (Frame.size? tail).map fun (n, body) => (addr, n, body)
        else none
      | _ => none
    else none
  | _ => none

def segment? (xs : Bytes) : Option (Segment × Bytes) :=
  match header? xs with
  | some (addr, n, body) =>
    if n ≤ 272 ∧ (body.take n).length = n then
      some (⟨addr, body.take n⟩, body.drop n)
    else none
  | none => none

def entries? : Nat → Bytes → Option (List Segment)
  | 0, xs => if xs.isEmpty then some [] else none
  | n + 1, xs =>
    match segment? xs with
    | none => none
    | some (s, rest) => (entries? n rest).map (s :: ·)

/-- Decode a whole section payload. Counts through three fit one ULEB digit. -/
def decode : Bytes → Option (List Segment)
  | [] => none
  | count :: xs =>
    if count.toNat ≤ 3 ∧ (xs.take 518).length < 518 then entries? count.toNat xs
    else none

/-- Both fixed section headers end at byte 2394 (exclusive).
Require the full certificate check before returning either plan. -/
def plans? (facts : Option Evidence) (m : Memory) (input output : Bytes) :
    Option (List Segment × List Segment) := do
  guard (Frame.verify facts m input output)
  let before ← decode ((input.drop 2394).take 518)
  let afterPlan ← decode ((output.drop 2394).take 239)
  return (before, afterPlan)

end Recompile.Wasm.Data
