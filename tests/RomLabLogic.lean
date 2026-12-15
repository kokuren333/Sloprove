/- Pointwise semantics for the immediate logical instructions at the CPU hook.
The input PC and elapsed ticks are the values after both bus reads. -/
namespace RomLab
abbrev Byte := BitVec 8

inductive Op where | band | bxor | bor

def original (op : Op) (x k : Byte) : Byte :=
  match op with
  | .band => x &&& k
  | .bxor => x ^^^ k
  | .bor => x ||| k

inductive Plan where | direct | identity | zero | ones

def choose : Op → Byte → Plan
  | .band, k => if k == 0 then .zero else if k == 255 then .identity else .direct
  | .bxor, k => if k == 0 then .identity else .direct
  | .bor, k => if k == 0 then .identity else if k == 255 then .ones else .direct

def run (p : Plan) (op : Op) (x k : Byte) : Byte :=
  match p with
  | .direct => original op x k
  | .identity => x
  | .zero => 0
  | .ones => 255

theorem choose_correct (op : Op) (x k : Byte) :
    run (choose op k) op x k = original op x k := by
  cases op <;> simp only [choose] <;> (repeat' split) <;>
    simp_all [run, original]
  · exact BitVec.and_allOnes.symm
  · exact BitVec.or_allOnes.symm

def observe (op : Op) (a : Byte) (pc ticks : Nat) :=
  (a, a == 0, false, match op with | .band => true | _ => false, false, pc, ticks)

theorem same_observation (op : Op) (x k : Byte) (pc ticks : Nat) :
    observe op (run (choose op k) op x k) pc ticks =
    observe op (original op x k) pc ticks := by rw [choose_correct]

def table : String := String.ofList <|
  [Op.band, .bxor, .bor].flatMap fun op =>
    (List.range 256).map fun k =>
      match choose op (BitVec.ofNat 8 k) with
      | .direct => 'd' | .identity => 'i' | .zero => 'z' | .ones => 'f'
end RomLab
