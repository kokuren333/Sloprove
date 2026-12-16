import AxiomLang.RecompileWasmZero

/-! Section framing for the fixed Watris proposal. Reserve one of 32 sections
for data. Neither surrounding walk can cross a proposed data boundary. -/

namespace Recompile.Wasm.Frame

open Recompile.Wasm.Zero Recompile.Wasm.Zero.Watris

def preamble : Bytes := [0,97,115,109,1,0,0,0]

def featureName : Bytes := 15 :: "target_features".toUTF8.data.toList

/-- Minimal unsigned LEB sizes below 16384. Decline other encodings. -/
def size? : Bytes → Option (Nat × Bytes)
  | [] => none
  | x :: xs =>
    if x.toNat < 128 then some (x.toNat, xs)
    else match xs with
    | [] => none
    | y :: rest =>
      if 0 < y.toNat ∧ y.toNat < 128 then
        some (x.toNat - 128 + 128 * y.toNat, rest)
      else none

/-- Consume the whole slice, returning unused section slots.
Custom sections leave the last standard ID unchanged. -/
def walk : Nat → UInt8 → Bytes → Option Nat
  | fuel, _, [] => some fuel
  | 0, _, _ :: _ => none
  | fuel + 1, prev, k :: xs =>
    match size? xs with
    | none => none
    | some (n, body) =>
      let payload := body.take n
      if payload.length = n ∧
          ((k = 0 ∧ payload.take featureName.length = featureName) ∨
           (prev < k ∧ k ∈ ([1,2,3,5,6,7,8,10] : Bytes))) then
        walk fuel (if k = 0 then prev else k) (body.drop n)
      else none

def surrounds (pre post : Bytes) : Bool :=
  pre.take 8 == preamble &&
  match walk 31 0 (pre.drop 8) with
  | none => false
  | some remaining => (walk remaining 11 post).isSome

/-- Compare the complete candidate. The proposal checks the bounded input
length and both exact data encodings before we inspect the surrounding slices. -/
def verify (facts : Option Evidence) (m : Memory) (input output : Bytes) : Bool :=
  match propose facts m input with
  | none => false
  | some candidate =>
    candidate == output && surrounds (input.take 2391) (input.drop 2912)

end Recompile.Wasm.Frame
