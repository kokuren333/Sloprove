import AxiomVM.Encoding

/-! # Exact two-input bilinear readout with an integer row multiplier -/

open AxiomLang AxiomVM

namespace Recompile.Factor

structure Input where
  x : Int
  z : Int
  y : Int
  w : Int

structure Matrix where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

/-- Authoritative scalar specification for (x,z) M (y,w)ᵀ. -/
def score (m : Matrix) (i : Input) : Int :=
  (i.y * m.a + i.w * m.b) * i.x + (i.y * m.c + i.w * m.d) * i.z

structure Factors where
  a : Int
  b : Int
  k : Int
deriving DecidableEq

def expand (p : Factors) : Matrix := ⟨p.a,p.b,p.k*p.a,p.k*p.b⟩

inductive Layer where
  | dense (m : Matrix)
  | shared (p : Factors)

def matrix : Layer → Matrix
  | .dense m => m
  | .shared p => expand p

abbrev Context := [Ty.int, .int, .int, .int]
def inputs (i : Input) : Env Context := .cons i.x (.cons i.z (.cons i.y (.cons i.w .nil)))
def values (i : Input) : List Value := [.int i.x, .int i.z, .int i.y, .int i.w]

def dot (a b : Int) : Expr Context .int :=
  .add (.mul (.var (.succ (.succ .zero))) (.litInt a))
    (.mul (.var (.succ (.succ (.succ .zero)))) (.litInt b))

def source : Layer → Expr Context .int
  | .dense m => .add (.mul (dot m.a m.b) (.var .zero))
      (.mul (dot m.c m.d) (.var (.succ .zero)))
  | .shared p => .mul (dot p.a p.b)
      (.add (.mul (.var (.succ .zero)) (.litInt p.k)) (.var .zero))

def row (a b : Int) : List Instr :=
  [.load 2, .pushInt a, .mul, .load 3, .pushInt b, .mul, .add]

def code : Layer → List Instr
  | .dense m => row m.a m.b ++ [.load 0, .mul] ++ row m.c m.d ++ [.load 1, .mul, .add]
  | .shared p => row p.a p.b ++ [.load 1, .pushInt p.k, .mul, .load 0, .add, .mul]

def bits (l : Layer) := encodeCode (code l)

/-- Division only proposes a multiplier. Check both columns and all opcodes below. -/
def propose (ops : List Instr) : Option Factors :=
  match ops[1]?, ops[4]?, ops[10]?, ops[13]? with
  | some (Instr.pushInt a), some (Instr.pushInt b), some (Instr.pushInt c), some (Instr.pushInt d) =>
    some ⟨a,b,if a = 0 then d / b else c / a⟩
  | _, _, _, _ => none

def lift (bs : List Bool) : Option Factors := do
  guard ((bs.take 257).length ≤ 256)
  let ops ← decodeCode bs
  let p ← propose ops
  guard ((p.a ≠ 0 ∨ p.b ≠ 0) ∧ ops = code (.dense (expand p)))
  return p

def within (cap : Nat) (s : List Value) : Bool :=
  s.all fun
    | .int v => decide (v.natAbs ≤ cap)
    | _ => false

/-- Check the initial stack and every instruction boundary, including the result. -/
def checkSteps (m cap : Nat) (env : List Value) : Nat → List Instr → List Value → Bool
  | _, [], s => within cap s
  | 0, _ :: _, _ => false
  | f+1, op :: ops, s =>
    within cap s && match step m env op s with
      | .error _ => false
      | .ok next => checkSteps m cap env f ops next

/-- Offline rewrite for this input and ceiling only. Neither run is authorized on refusal. -/
def recompile (m f cap : Nat) (i : Input) (bs : List Bool) : Option (List Bool × Nat) := do
  guard (4 ≤ m ∧ 19 ≤ f)
  let p ← lift bs
  guard (checkSteps m cap (values i) f (code (.dense (expand p))) [])
  guard (checkSteps m cap (values i) (f-6) (code (.shared p)) [])
  return (bits (.shared p), f-6)

end Recompile.Factor
