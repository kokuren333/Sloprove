import AxiomLang.RecompileSM83

/-! SM83 ADC A,n8. The caller supplies the two bytes and owns both fetches. -/

open AxiomLang AxiomVM
open Recompile.Wasm (Bytes constant)

namespace Recompile.SM83.ADC

/-! Specification. Slot one is the original carry, represented as an integer bit. -/

def source (x : UInt8) : Expr [.int, .int] .int :=
  .add (.add (.var .zero) (.var (.succ .zero))) (.litInt x.toNat)

def sum (a x : UInt8) (c : Bool) : Int :=
  (source x).eval (.cons (a.toNat : Int) (.cons (c.toNat : Int) .nil))

def arithmetic (a x : UInt8) (c : Bool) : AF :=
  let t := (sum a x c).toNat
  ⟨UInt8.ofNat t, decide (t % 256 = 0), false,
    decide (16 ≤ a.toNat % 16 + x.toNat % 16 + c.toNat), decide (256 ≤ t)⟩

def spec (x : UInt8) (s : State) : State :=
  ⟨arithmetic s.af.a x s.af.c, UInt16.ofNat ((s.pc.toNat + 2) % 65536), s.ticks + 8⟩

/-! Implementation. Exact decoding and the unwrapped VM computation. -/

def lift : Bytes → Option UInt8
  | [op,x] => if op = 0xce then some x else none
  | _ => none

def code (x : UInt8) : List Instr :=
  [.load 0, .load 1, .add, .pushInt x.toNat, .add]

def bits (x : UInt8) := encodeCode (code x)

/-- The two-byte signed LEB range of Wasm.constant. -/
abbrev Offset := { k : Int // -8192 ≤ k ∧ k < 8192 }

def unsigned (x : UInt8) : Offset :=
  ⟨x.toNat, by have := x.toNat_lt; omega⟩

def signed (x : UInt8) : Offset :=
  ⟨if x.toNat < 128 then (x.toNat : Int) else x.toNat - 256,
    by have := x.toNat_lt; split <;> omega⟩

/-- Only the accumulator offset may change. Both wrap tests retain the
original immediate and add carry without reducing their thresholds. -/
def eval (k : Offset) (a x : UInt8) (c : Bool) : AF :=
  let r := (((a.toNat : Int) + c.toNat + k.val) % 256).toNat
  ⟨UInt8.ofNat r, decide (r = 0), false,
    decide (r % 16 < x.toNat % 16 + c.toNat), decide (r < x.toNat + c.toNat)⟩

/-- Called after ordinary fetch with old AF and already advanced PC and time. -/
def postFetch (x : UInt8) (s : State) : State :=
  {s with af := eval (signed x) s.af.a x s.af.c}

def stepAdcImm (b : Bytes) (s : State) : Option State := do
  let x ← lift b
  return postFetch x {s with pc := s.pc + 2, ticks := s.ticks + 8}

/-- Binary i32 export f(A, carry) returning the packed AF word.
The caller supplies A in 0..255 and carry in 0..1. -/
def header : Bytes :=
  [0,97,115,109,1,0,0,0,1,7,1,96,2,127,127,1,127,3,2,1,0,7,5,1,1,102,0,0,10]

def bump (k : Int) : Bytes :=
  if k = 0 then [] else constant k ++ [106]

def body (k : Offset) (x : UInt8) : Bytes :=
  -- Add A and carry, apply the offset, mask and save r in local 0.
  [32,0,32,1,106] ++ bump k.val ++
  [65,255,1,113,34,0,65,8,116,32,0,69,65,7,116,114] ++
  -- H and C use unsigned comparisons. Local 1 still holds carry.
  [32,0,65,15,113,32,1] ++ bump (x.toNat % 16 : Nat) ++ [73,65,5,116,114] ++
  [32,0,32,1] ++ bump x.toNat ++ [73,65,4,116,114]

def emit (k : Offset) (x : UInt8) : Bytes :=
  let ops := body k x
  header ++ [UInt8.ofNat (ops.length + 4),1,UInt8.ofNat (ops.length + 2),0] ++
    ops ++ [11]

def recompile (b : Bytes) : Option Bytes :=
  (lift b).map fun x => emit (signed x) x

end Recompile.SM83.ADC
