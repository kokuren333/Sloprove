import AxiomLang.RecompileWasm

/-! # Signed threshold masks from one typed conditional

A single signed sample in slot zero. Both branches are total constants.
The Wasm comparison already produces the desired integer mask.
-/

open AxiomLang AxiomVM Recompile.Wasm

namespace Recompile

structure Mask where
  cut : Int
  fits : small cut = true
deriving DecidableEq

namespace Mask

def ofCut (k : Int) : Option Mask :=
  if h : small k = true then some ⟨k,h⟩ else none

def source (p : Mask) : Expr [.int] .int :=
  .ite (.lt (.var .zero) (.litInt p.cut)) (.litInt 1) (.litInt 0)

def value (p : Mask) (x : Int) : Int := p.source.eval (.cons x .nil)

def code (p : Mask) : List Instr :=
  [.load 0, .pushInt p.cut, .lt, .pushInt 1, .pushInt 0, .select]

def bits (p : Mask) : List Bool := encodeCode p.code

def fromBits (bs : List Bool) : Option Mask := do
  guard ((bs.take 97).length ≤ 96)
  let ops ← decodeCode bs
  let Instr.pushInt k ← ops[1]? | none
  let p ← ofCut k
  guard (ops = p.code)
  return p

inductive Form where
  | branch
  | direct
deriving DecidableEq

/-- One export f : i32 → i32. No imports, extra locals, memory or start. -/
def header : Bytes :=
  [0,97,115,109,1,0,0,0,1,6,1,96,1,127,1,127,3,2,1,0,7,5,1,1,102,0,0,10]

def ops (p : Mask) (f : Form) : Bytes :=
  [32,0,65,digit p.cut,72] ++ match f with
    | .branch => [4,127,65,1,5,65,0,11]
    | .direct => []

def emit (p : Mask) (f : Form) : Bytes :=
  let body := p.ops f
  header ++ [UInt8.ofNat (body.length + 4),1,UInt8.ofNat (body.length + 2),0] ++
    body ++ [11]

/-- The immediate and first byte after lt_s suggest a parse. Only a
complete byte match admits it, including type, lengths and both arms. -/
def lift (b : Bytes) : Option (Mask × Form) := do
  guard ((b.take 47).length ≤ 46)
  let d ← b[35]?
  let p ← ofCut (sign7 d)
  let f := if b[37]? = some 11 then Form.direct else Form.branch
  guard (b = p.emit f)
  return (p, f)

/-- Execute the admitted instruction bytes with a signed i32 argument.
The direct body returns the comparison. The structured body tests it
for nonzero and returns the literal from the selected arm. -/
def execute (x : Int) : Bytes → Option Int
  | 32 :: 0 :: 65 :: d :: 72 :: tail =>
    let c : Int := if x < sign7 d then 1 else 0
    match tail with
    | [11] => some c
    | [4,127,65,t,5,65,e,11,11] => some (sign7 (if c ≠ 0 then t else e))
    | _ => none
  | _ => none

def run (b : Bytes) (x : Int) : Option Int := do
  guard (-2147483648 ≤ x ∧ x < 2147483648)
  let _ ← lift b
  execute x (b.drop 32)

def recompile (b : Bytes) : Option Bytes :=
  (lift b).map fun (p, _) => p.emit .direct

inductive Verdict where
  | equivalent
  | different (sample : Int)
deriving DecidableEq

/-- Offline cross-check of two supplied artifacts. Unsupported inputs
return none, distinct from a reproducible disagreement. -/
def check (bs : List Bool) (b : Bytes) : Option Verdict := do
  let p ← fromBits bs
  let (q, _) ← lift b
  return if p = q then .equivalent else .different (min p.cut q.cut)

end Mask
end Recompile
