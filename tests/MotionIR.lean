import AxiomVM.SessionEntry

/- One tick. Slots 0, 1, 2 are x, left, right. Only x persists.
   The host supplies fresh inputs. No guest admission or state mutation. -/
namespace MotionIR
open AxiomLang AxiomVM

abbrev Slots : List Ty := [.int, .int, .int]

def env (x l r : Int) : Env Slots := .cons x (.cons l (.cons r .nil))

def motion : Expr Slots .int :=
  let y := Expr.sub (Γ := Slots)
    (.add (.var .zero) (.var (.succ (.succ .zero)))) (.var (.succ .zero))
  .ite (.lt y (.litInt 0)) (.litInt 0)
    (.ite (.lt (.litInt 152) y) (.litInt 152) y)

example : infer Slots motion.erase = some ⟨.int, motion⟩ := by rfl

def valid (x l r : Int) : Prop :=
  0 ≤ x ∧ x ≤ 152 ∧ 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1

instance (x l r : Int) : Decidable (valid x l r) := by
  unfold valid
  infer_instance

def spec (x l r : Int) := max 0 (min 152 (x + r - l))

-- Independent button table: no combined delta or clamp.
def expected (x l r : Int) : Int :=
  if l = r then x
  else if l = 1 then (if x = 0 then 0 else x - 1)
  else (if x = 152 then 152 else x + 1)

theorem bounds {x l r : Int} (h : valid x l r) :
    0 ≤ x + r ∧ x + r ≤ 153 ∧ -1 ≤ x + r - l ∧ x + r - l ≤ 153 := by
  unfold valid at h
  omega

theorem exact16 {x l r : Int} (h : valid x l r) :
    (Int16.ofInt x + Int16.ofInt r).toInt = x + r ∧
    (Int16.ofInt x + Int16.ofInt r - Int16.ofInt l).toInt = x + r - l := by
  have hb := bounds h
  rw [← Int16.ofInt_add, ← Int16.ofInt_sub]
  constructor <;> apply Int16.toInt_ofInt_of_le <;> omega

def evalTick (x l r : Int) : Int := motion.eval (env x l r)

theorem correct (x l r : Int) : evalTick x l r = spec x l r := by
  by_cases lo : x + r - l < 0 <;> by_cases hi : 152 < x + r - l <;>
    simp [evalTick, motion, env, Expr.eval, Var.lookup, lo, hi, spec] <;> omega

theorem preserves (x l r : Int) :
    0 ≤ evalTick x l r ∧ evalTick x l r ≤ 152 := by
  rw [correct]
  unfold spec
  omega

theorem table {x l r : Int} (h : valid x l r) : spec x l r = expected x l r := by
  unfold valid at h
  unfold spec expected
  repeat' split
  all_goals omega

def code := (compile motion).getD []
def slots (x l r : Int) : List Value := [.int x, .int l, .int r]

example : compile motion = some code := by rfl
example : budget motion = some (23, 6) := by rfl

theorem vm (x l r : Int) :
    exec 6 (slots x l r) 23 code [] = .cont [.int (spec x l r)] 0 := by
  rw [← correct]
  exact compile_budget_correct motion (env x l r) (vals := slots x l r)
    (code := code) (d := 6) (val := .int (motion.eval (env x l r)))
    rfl rfl rfl rfl []

-- An execution fault is distinct from an invalid argument.
inductive Result where
  | reject
  | fault
  | ok (x : Int)
deriving BEq, Repr

def tick (x l r : Int) : Result :=
  if valid x l r then
    match exec 6 (slots x l r) 23 code [] with
    | .cont [.int n] 0 => .ok n
    | _ => .fault
  else .reject

theorem contract (x l r : Int) :
    tick x l r = if valid x l r then .ok (expected x l r) else .reject := by
  unfold tick
  rw [vm]
  by_cases h : valid x l r
  · simp [h, table h]
  · simp [h]

theorem nextState {x l r n : Int} (h : tick x l r = .ok n) :
    valid x l r ∧ n = spec x l r ∧ 0 ≤ n ∧ n ≤ 152 := by
  rw [contract] at h
  split at h
  · rename_i hv
    rw [← table hv, ← correct] at h
    injection h with hn
    subst n
    exact ⟨hv, correct x l r, preserves x l r⟩
  · contradiction

-- Distinguish lexical scope, literal weight and missing environment.
example : checkClosed .int motion.erase = none := by rfl
example : AxiomVM.Kernel.sessionCap = 20 := by rfl
example : checkClosedWeighted 20 .int (.litInt 152) = none := by rfl
example : motion.erase.weight = 336 := by rfl
example : AxiomVM.Kernel.sessionBootRaw motion.erase = none := by rfl
example : exec 6 [] 23 code [] = .trap .unboundVar := by decide
example : exec 6 (slots 0 1 0) 22 code [] = .outOfFuel := by decide
example : exec 5 (slots 0 1 0) 23 code [] = .trap .stackOverflow := by decide

def cases612 : List (Int × Int × Int) :=
  (List.range 153).flatMap fun (i : Nat) =>
    let x := Int.ofNat i
    [(x,0,0), (x,0,1), (x,1,0), (x,1,1)]

def bad : List (Int × Int × Int) :=
  [(-1,0,1), (153,1,0), (0,-1,0), (152,2,0), (0,0,-1), (152,0,2),
   (65536,0,0), (0,65537,0), (0,0,-65536)]

def counts : Nat × Nat × Nat × Nat × Nat :=
  (cases612.length,
   cases612.countP fun (x,l,r) => motion.eval (env x l r) == expected x l r,
   cases612.countP fun (x,l,r) => tick x l r == .ok (expected x l r),
   bad.countP fun (x,l,r) => tick x l r == .reject,
   cases612.countP fun (x,l,r) => tick x r l != .ok (expected x l r))

#guard counts == (612,612,612,9,306)
#eval counts
#print axioms exact16
#print axioms nextState
#print axioms vm
#print axioms bounds
#print axioms preserves
#print axioms contract
end MotionIR
