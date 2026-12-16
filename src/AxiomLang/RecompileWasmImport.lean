import AxiomLang.RecompileWasmData

/-! A restricted import reader for the shared prefix of the Watris pair. -/

namespace Recompile.Wasm.Import

open Recompile.Wasm.Zero

def envName : Bytes := [3,101,110,118]

/-- Length-prefixed env.memory followed by memory kind and i32 limits with max. -/
def memoryHeader : Bytes := envName ++ [6,109,101,109,111,114,121,2,1]

/-- Consume one env function. Field names are ASCII and both the name
length and type index must fit in a single unsigned LEB digit. -/
def function? (xs : Bytes) : Option Bytes := do
  guard (xs.take 4 = envName)
  let n :: body := xs.drop 4 | none
  let field := body.take n.toNat
  guard (n.toNat < 128 ∧ field.length = n.toNat ∧ field.all (·.toNat < 128))
  let kind :: idx :: rest := body.drop n.toNat | none
  guard (kind = 0 ∧ idx.toNat < 128)
  return rest

def functions? : Nat → Bytes → Option Bytes
  | 0, xs => some xs
  | n + 1, xs => (function? xs).bind (functions? n)

/-- Exactly six functions and a final memory. Return its minimum in pages.
The two remaining digits must encode minimum and maximum one. -/
def decode (payload : Bytes) : Option Nat := do
  guard ((payload.take 85).length = 84)
  let count :: entries := payload | none
  guard (count = 7)
  let memory ← functions? 6 entries
  guard (memory.take 13 = memoryHeader)
  let [lo, hi] := memory.drop 13 | none
  guard (lo = 1 ∧ hi = 1)
  return lo.toNat

/-- The only section before imports is type, with 36 opaque bytes. -/
def minimum? (file : Bytes) : Option Nat := do
  let types := (file.drop 10).take 36
  let imports := (file.drop 48).take 84
  guard (types.length = 36 ∧
    file.take 132 = Frame.preamble ++ [1,36] ++ types ++ [2,84] ++ imports)
  decode imports

def capacity (pages : Nat) : Nat := pages * 65536

/-- Data.plans? checks prefix equality, so read the shared imports once. -/
def plans? (facts : Option Evidence) (m : Memory) (input output : Bytes) :
    Option (Nat × List Segment × List Segment) := do
  let pages ← minimum? input
  let plans ← Data.plans? facts m input output
  return (pages, plans)

end Recompile.Wasm.Import
