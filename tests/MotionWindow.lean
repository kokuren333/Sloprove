import AxiomVM.SessionEntry

namespace MotionWindow
open AxiomLang AxiomVM AxiomVM.Kernel

def original (m s : Int) : Expr [.int,.int,.int] .int :=
  let y := Expr.add (Γ := [.int,.int,.int]) (.var .zero)
    (.mul (.litInt s) (.sub (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  .ite (.lt y (.litInt 0)) (.litInt 0)
    (.ite (.lt (.litInt m) y) (.litInt m) y)

theorem diagnosis (m s : Int) :
    (original m s).erase.weight = 38 + 2*m.natAbs + 3*s.natAbs ∧
    checkClosed .int (original m s).erase = none ∧
    budget (original m s) = some (29,8) ∧
    sessionBootRaw (original m s).erase = none := by
  have hw : (original m s).erase.weight = 38 + 2*m.natAbs + 3*s.natAbs := by
    simp [original, Expr.erase, Var.index, Raw.weight]; omega
  refine ⟨hw, rfl, rfl, ?_⟩
  apply sessionBootRawAt_none_of_tooHeavy
  rw [hw, sessionCap]; omega

example : sessionBootRaw (.var 0) = none := by rfl
example : sessionBootRaw (.litInt 20) = none := by rfl
example : (sessionBootRaw (.litInt 19)).isSome = true := by rfl
example : sessionBootRaw (.app (.lam .int (.var 0)) (.litInt 1)) = none := by rfl

-- Specialize only the distance class. The session evaluates direction and saturation.
def lower (s d l r : Int) : Raw :=
  let n := Raw.litInt s
  let a := Raw.litInt d
  .mul (.sub (.litInt r) (.litInt l)) (if d > 2 then n else .ite (.lt a n) a n)

def finish (p : Raw) := (sessionRunRaw 10 1 10 p).map (fun t => t.1.finished)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem executes (s d l r : Int) (hs : s = 1 ∨ s = 2) (hd : 0 ≤ d)
    (hl : l = 0 ∨ l = 1) (hr : r = 0 ∨ r = 1) :
    (lower s d l r).weight ≤ sessionCap ∧
    (sessionBootRaw (lower s d l r)).isSome = true ∧
    finish (lower s d l r) = some [(1,[.int ((r-l)*min d s)])] := by
  by_cases h : d > 2
  · simp only [lower, ite_eq_left h, show min d s = s by omega]
    rcases hs with rfl|rfl <;> rcases hl with rfl|rfl <;> rcases hr with rfl|rfl <;> decide
  · have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases e with rfl|rfl|rfl <;> rcases hs with rfl|rfl <;>
      rcases hl with rfl|rfl <;> rcases hr with rfl|rfl <;> decide

def valid (m s x l r : Int) : Prop :=
  (m = 152 ∨ m = 100) ∧ (s = 1 ∨ s = 2) ∧ 0 ≤ x ∧ x ≤ m ∧
  (l = 0 ∨ l = 1) ∧ (r = 0 ∨ r = 1)
instance (m s x l r : Int) : Decidable (valid m s x l r) := by
  unfold valid; infer_instance

def room (m x l r : Int) := if l < r then m-x else x
def spec (m s x l r : Int) := max 0 (min m (x+s*(r-l)))
def tick (m s x l r : Int) : Option Int :=
  if valid m s x l r then
    match finish (lower s (room m x l r) l r) with
    | some [(1,[.int z])] => some (x+z)
    | _ => none
  else none

theorem reject {m s x l r : Int} (h : ¬valid m s x l r) :
    tick m s x l r = none := by simp [tick,h]

theorem correct {m s x l r : Int} (h : valid m s x l r) :
    tick m s x l r = some (spec m s x l r) ∧
    0 ≤ spec m s x l r ∧ spec m s x l r ≤ m := by
  unfold tick
  rw [ite_eq_left h]
  obtain ⟨hm,hs,hx,hu,hl,hr⟩ := h
  have hd : 0 ≤ room m x l r := by unfold room; split <;> omega
  rw [(executes s _ l r hs hd hl hr).2.2]
  change some (x+(r-l)*min (room m x l r) s) = _ ∧ _
  unfold spec room
  rcases hl with rfl|rfl <;> rcases hr with rfl|rfl <;>
    simp <;> omega

theorem signed {m s x l r : Int} (h : valid m s x l r) :
    (Int16.ofInt r - Int16.ofInt l).toInt = r-l ∧
    (Int16.ofInt s * (Int16.ofInt r - Int16.ofInt l)).toInt = s*(r-l) ∧
    (Int16.ofInt x + Int16.ofInt s * (Int16.ofInt r - Int16.ofInt l)).toInt =
      x+s*(r-l) ∧
    (Int16.ofInt x + Int16.ofInt ((r-l)*min (room m x l r) s)).toInt =
      spec m s x l r := by
  rw [← Int16.ofInt_sub, ← Int16.ofInt_mul, ← Int16.ofInt_add, ← Int16.ofInt_add]
  obtain ⟨hm,hs,hx,hu,hl,hr⟩ := h
  unfold spec room
  rcases hl with rfl|rfl <;> rcases hr with rfl|rfl <;>
    simp only [show (0:Int) - 1 = -1 by decide, Int.sub_self, Int.sub_zero,
      Int.mul_neg, Int.neg_mul, Int.one_mul, Int.zero_mul, Int.mul_one, Int.mul_zero] <;>
    repeat' constructor
  all_goals
    try split
  all_goals
    rw [Int16.toInt_ofInt_of_le] <;> omega

#print axioms diagnosis
#print axioms executes
#print axioms correct
#print axioms reject
#print axioms signed
end MotionWindow

namespace MotionWindow
open AxiomLang AxiomVM AxiomVM.Kernel
theorem refinement {m s x l r : Int} (h : valid m s x l r) :
    tick m s x l r = some ((original m s).eval (.cons x (.cons l (.cons r .nil)))) := by
  rw [(correct h).1]
  have hm : 0 ≤ m := by unfold valid at h; omega
  by_cases a : x + s * (r-l) < 0 <;> by_cases b : m < x + s * (r-l) <;>
    simp [original, Expr.eval, Var.lookup, spec, a, b, Int.max_def, Int.min_def] <;> grind

def wire (m s : Int) :=
  ("{\"op\":\"move\",\"min\":0,\"max\":" ++ toString m ++ ",\"step\":" ++ toString s ++ "}\n").toUTF8

def configs : List (Int × Int) := [(152,1),(100,2),(100,1),(152,2)]
def parseSpec (b : ByteArray) := configs.find? (fun p => wire p.1 p.2 == b)

example : (sessionRunRaw 10 1 9 (lower 2 2 1 1)).map (fun p => (p.1.finished, p.2))
    = some ([],9) := by decide
#print axioms refinement
end MotionWindow

namespace MotionWindow
open AxiomLang

-- Only specialize the exact source tree for the decoded configuration.
def convert (m s : Int) (src : Expr [.int,.int,.int] .int) (x l r : Int) :=
  if src.erase = (original m s).erase then tick m s x l r else none

theorem conversion {m s x l r : Int} (h : valid m s x l r) :
    convert m s (original m s) x l r =
      some ((original m s).eval (.cons x (.cons l (.cons r .nil)))) := by
  simp [convert, refinement h]

theorem mismatch {m s x l r : Int} {src : Expr [.int,.int,.int] .int}
    (h : src.erase ≠ (original m s).erase) : convert m s src x l r = none := by
  simp [convert,h]

theorem invalidWire (b : ByteArray)
    (a : (wire 152 1 == b) = false) (c : (wire 100 2 == b) = false)
    (d : (wire 100 1 == b) = false) (e : (wire 152 2 == b) = false) :
    parseSpec b = none := by
  simp [parseSpec, configs, List.find?, a,c,d,e]

#guard configs.all fun p => parseSpec (wire p.1 p.2) == some p
#print axioms conversion
#print axioms mismatch
#print axioms invalidWire
end MotionWindow
