import AxiomLang.RecompileMask

/-! One ordinary SM83 ADD A,n8 instruction, given both fetched bytes.
The Wasm export supplies only the arithmetic part of the step. -/

open AxiomLang AxiomVM
open Recompile.Wasm (Bytes constant)

namespace Recompile.SM83

structure AF where
  a : UInt8
  z : Bool
  n : Bool
  h : Bool
  c : Bool
deriving DecidableEq, Repr

structure State where
  af : AF
  pc : UInt16
  ticks : Nat
deriving DecidableEq, Repr

/-! Specification. The shared expression computes the untruncated sum. -/

def source (imm : UInt8) : Expr [.int] .int :=
  .add (.var .zero) (.litInt imm.toNat)

def sum (a imm : UInt8) : Int :=
  (source imm).eval (.cons (a.toNat : Int) .nil)

def arithmetic (a imm : UInt8) : AF :=
  let total := (sum a imm).toNat
  ⟨UInt8.ofNat total, decide (total % 256 = 0), false,
   decide (16 ≤ a.toNat % 16 + imm.toNat % 16), decide (256 ≤ total)⟩

def spec (imm : UInt8) (s : State) : State :=
  ⟨arithmetic s.af.a imm, UInt16.ofNat ((s.pc.toNat + 2) % 65536), s.ticks + 8⟩

/-! Implementation. Match one exact instruction, with no suffix. -/

def lift : Bytes → Option UInt8
  | [op, imm] => if op = 0xc6 then some imm else none
  | _ => none

def bits (imm : UInt8) : List Bool :=
  encodeCode [.load 0, .pushInt imm.toNat, .add]

structure Plan where
  half : Bool
  carry : Bool
deriving DecidableEq, Repr

def choose (imm : UInt8) : Plan :=
  ⟨imm % 16 != 0, imm != 0⟩

/-- Detect wrap by comparing the low result against the immediate. -/
def eval (p : Plan) (a imm : UInt8) : AF :=
  let r := a + imm
  ⟨r, decide (r = 0), false, p.half && decide (r % 16 < imm % 16),
    p.carry && decide (r < imm)⟩

def stepAddImm (input : Bytes) (s : State) : Option State := do
  let imm ← lift input
  return ⟨eval (choose imm) s.af.a imm, s.pc + 2, s.ticks + 8⟩

def AF.pack (v : AF) : Nat :=
  v.a.toNat * 256 + v.z.toNat * 128 + v.n.toNat * 64 + v.h.toNat * 32 + v.c.toNat * 16

/-- Unary i32 function on byte inputs, returning A in bits 15..8 and
ZNHC in bits 7..4. Local 0 is reused for the wrapped result. -/
def body (p : Plan) (imm : UInt8) : Bytes :=
  [32,0] ++ constant imm.toNat ++ [106,65,255,1,113,34,0,65,8,116,
    32,0,69,65,7,116,114] ++
  (if p.half then [32,0,65,15,113,65,imm % 16,73,65,5,116,114] else []) ++
  (if p.carry then [32,0] ++ constant imm.toNat ++ [73,65,4,116,114] else [])

def emit (p : Plan) (imm : UInt8) : Bytes :=
  let ops := body p imm
  Mask.header ++ [UInt8.ofNat (ops.length + 4),1,UInt8.ofNat (ops.length + 2),0] ++
    ops ++ [11]

def recompile (input : Bytes) : Option Bytes :=
  (lift input).map fun imm => emit (choose imm) imm

end Recompile.SM83
