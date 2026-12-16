import AxiomLang.RecompileWasm

/-! Ordered, constant-offset active writes to memory 0 before the start function. -/

namespace Recompile.Wasm.Zero

abbrev Memory := Nat → UInt8

structure Segment where
  offset : Nat
  bytes : Bytes

def Segment.stop (s : Segment) := s.offset + s.bytes.length

def Segment.write (s : Segment) (m : Memory) : Memory := fun i =>
  if h : s.offset ≤ i ∧ i < s.stop then
    s.bytes[i - s.offset]'(by unfold Segment.stop at h; omega)
  else m i

/-- A failed write leaves the preceding writes visible to the host. -/
inductive Outcome where
  | done (memory : Memory)
  | trap (memory : Memory)

def initMemory (limit : Nat) : List Segment → Memory → Outcome
  | [], m => .done m
  | s :: rest, m =>
    if s.stop ≤ limit then initMemory limit rest (s.write m) else .trap m

/-- Facts supplied separately by the host contract and module analysis.
Missing evidence is represented by none. -/
structure Evidence where
  fresh_zero : Bool
  noPassiveReads : Bool
  noIndexUses : Bool
deriving DecidableEq

def required : Evidence := ⟨true, true, true⟩

/-- Check a proposed cut in an ordered plan. Only inspect the host after
checking the bounds. The memory argument is the pre-initialization snapshot. -/
def check (facts : Option Evidence) (limit : Nat) (m : Memory)
    (prior : List Segment) (z : Segment) : Bool :=
  decide (facts = some required) &&
  decide (z.stop ≤ limit) &&
  prior.all (fun s => decide (s.stop ≤ limit ∧
    (s.stop ≤ z.offset ∨ z.stop ≤ s.offset ∨ s.bytes.length = 0 ∨ z.bytes.length = 0))) &&
  z.bytes.all (· == 0) &&
  (List.range z.bytes.length).all (fun j => m (z.offset + j) == 0)

namespace Watris

def prior (a b : Bytes) : List Segment := [⟨6560, a⟩, ⟨6736, b⟩]

def last (c : Bytes) : Segment := ⟨6800, c⟩

/-- Fixed active headers. Payload bytes and the surrounding bytes are
parameters. Section payload lengths are 518 (three) and 239 (two). -/
def retained (a b : Bytes) : Bytes :=
  [0,65,160,51,11,169,1] ++ a ++ [0,65,208,52,11,56] ++ b

def source (pre a b c post : Bytes) : Bytes :=
  pre ++ [11,134,4,3] ++ retained a b ++ [0,65,144,53,11,144,2] ++ c ++ post

def target (pre a b post : Bytes) : Bytes :=
  pre ++ [11,239,1,2] ++ retained a b ++ post

/-- A fixed-layout byte witness. The caller must independently establish
the section boundary, memory declaration and absence of data consumers. -/
def propose (facts : Option Evidence) (m : Memory) (input : Bytes) : Option Bytes :=
  if (input.take 2988).length != 2987 then none else
  let pre := input.take 2391
  let a := (input.drop 2402).take 169
  let b := (input.drop 2577).take 56
  let c := (input.drop 2640).take 272
  let post := input.drop 2912
  if input == source pre a b c post && check facts 65536 m (prior a b) (last c)
  then some (target pre a b post)
  else none

end Watris
end Recompile.Wasm.Zero
