import AxiomLang.RecompileMask
import AxiomLang.RecompilePareto

/-! # Signed clamp through typed VM code and three unary Wasm schedules -/

open AxiomLang AxiomVM
open Recompile.Wasm (Bytes digit sign7)

namespace Recompile

structure Clamp where
  lo : Int
  hi : Int
  valid : -64 ≤ lo ∧ lo < hi ∧ hi < 64
deriving DecidableEq

namespace Clamp

def make (l h : Int) : Option Clamp :=
  if ok : -64 ≤ l ∧ l < h ∧ h < 64 then some ⟨l,h,ok⟩ else none

/-- The common typed specification. -/
def source (p : Clamp) : Expr [.int] .int :=
  .ite (.lt (.var .zero) (.litInt p.lo)) (.litInt p.lo)
    (.ite (.lt (.var .zero) (.litInt p.hi)) (.var .zero) (.litInt p.hi))

def value (p : Clamp) (x : Int) : Int := p.source.eval (.cons x .nil)

def code (p : Clamp) : List Instr :=
  [.load 0, .pushInt p.lo, .lt, .pushInt p.lo, .load 0, .pushInt p.hi, .lt,
    .load 0, .pushInt p.hi, .select, .select]

def bits (p : Clamp) := encodeCode p.code

def suggest (ops : List Instr) : Option Clamp :=
  match ops[1]?, ops[5]? with
  | some (Instr.pushInt l), some (Instr.pushInt h) => make l h
  | _, _ => none

def fromBits (bs : List Bool) : Option Clamp := do
  guard ((bs.take 310).length ≤ 309)
  let ops ← decodeCode bs
  let p ← suggest ops
  guard (ops = p.code)
  return p

/-- Pure, single-result Wasm trees. Immediates are signed seven-bit digits
in the admitted images. Operand depth excludes labels and call frames. -/
inductive Term where
  | get
  | lit (d : UInt8)
  | lt (a b : Term)
  | branch (c t e : Term)
  | sel (t e c : Term)

def Term.bytes : Term → Bytes
  | .get => [32,0]
  | .lit d => [65,d]
  | .lt a b => a.bytes ++ b.bytes ++ [72]
  | .branch c t e => c.bytes ++ [4,127] ++ t.bytes ++ [5] ++ e.bytes ++ [11]
  | .sel t e c => t.bytes ++ e.bytes ++ c.bytes ++ [27]

def Term.eval (x : Int) : Term → Int
  | .get => x
  | .lit d => sign7 d
  | .lt a b => if a.eval x < b.eval x then 1 else 0
  | .branch c t e => if c.eval x ≠ 0 then t.eval x else e.eval x
  | .sel t e c =>
    let a := t.eval x
    let b := e.eval x
    if c.eval x ≠ 0 then a else b

/-- Static maximum over paths. Both values remain live during select's test. -/
def Term.depth : Term → Nat
  | .get | .lit _ => 1
  | .lt a b => max a.depth (1 + b.depth)
  | .branch c t e => max c.depth (max t.depth e.depth)
  | .sel t e c => max t.depth (max (1 + e.depth) (2 + c.depth))

/-- Execute with free operand slots. An if consumes its condition before
entering one arm. A select evaluates both values before the condition. -/
def Term.execute (x : Int) (free : Nat) : Term → Option Int
  | .get => if free = 0 then none else some x
  | .lit d => if free = 0 then none else some (sign7 d)
  | .lt a b => do
    let l ← a.execute x free
    let r ← b.execute x (free - 1)
    return if l < r then 1 else 0
  | .branch c t e => do
    let v ← c.execute x free
    if v ≠ 0 then t.execute x free else e.execute x free
  | .sel t e c => do
    let a ← t.execute x free
    let b ← e.execute x (free - 1)
    let v ← c.execute x (free - 2)
    return if v ≠ 0 then a else b

inductive Form where
  | nested
  | eager
  | reordered
deriving DecidableEq

def tree (p : Clamp) (f : Form) : Term :=
  let l := Term.lit (digit p.lo)
  let h := Term.lit (digit p.hi)
  let inner := Term.sel .get h (.lt .get h)
  match f with
  | .nested => .branch (.lt .get l) l (.branch (.lt .get h) .get h)
  | .eager => .sel l inner (.lt .get l)
  | .reordered => .sel inner l (.lt l .get)

def emit (p : Clamp) (f : Form) : Bytes :=
  let body := (p.tree f).bytes
  Mask.header ++ [UInt8.ofNat (body.length + 4),1,UInt8.ofNat (body.length + 2),0] ++
    body ++ [11]

/-- Fixed offsets only propose a parse. Check every byte before returning it. -/
def probe (b : Bytes) : Form × Nat × Nat :=
  if b[36]? = some 72 then (.nested,35,45)
  else if b[32]? = some 65 then (.eager,33,37)
  else (.reordered,43,35)

def lift (b : Bytes) : Option (Clamp × Form) := do
  guard ((b.take 58).length ≤ 57)
  let (f,i,j) := probe b
  let l ← b[i]?
  let h ← b[j]?
  let p ← make (sign7 l) (sign7 h)
  guard (b = p.emit f)
  return (p,f)

def run (b : Bytes) (x : Int) : Option Int := do
  guard (-2147483648 ≤ x ∧ x < 2147483648)
  let (p,f) ← lift b
  return (p.tree f).eval x

/-- Offline, same specification and target. Require both static costs. -/
def check (p : Clamp) (cap : Nat) (b : Bytes) : Option (Pareto.Cost 2) := do
  let (q,f) ← lift b
  let depth := (q.tree f).depth
  guard (q = p ∧ depth ≤ cap)
  return fun i => if i.val = 0 then b.length else depth

def best (cap : Nat) : Form := if 4 ≤ cap then .reordered else .nested

/-- Minimize bytes subject to the operand cap. Reject an over-budget
source even when a feasible replacement exists. No execution on refusal. -/
def recompile (cap : Nat) (b : Bytes) : Option Bytes := do
  let (p,f) ← lift b
  guard ((p.tree f).depth ≤ cap)
  return p.emit (best cap)

end Clamp
end Recompile
