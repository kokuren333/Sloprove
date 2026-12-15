import AxiomVM.SessionEntry
namespace MotionDigits
open AxiomLang AxiomVM AxiomVM.Kernel
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def run (n : Nat) (p : Raw) : Option Int :=
  match sessionRunRaw n 1 n p with
  | some (st,u) =>
    match st.ready, st.trapped, st.finished with
    | [], [], [(1,[.int z])] => if u = n then some z else none
    | _,_,_ => none
  | none => none

def plus (a b : Int) : Raw := .add (.litInt a) (.litInt b)
theorem addOk (a b : Int) (h : a.natAbs + b.natAbs ≤ 17) :
    run 3 (plus a b) = some (a+b) := by
  have hw : (plus a b).weight ≤ sessionCap := by simp [sessionCap,plus,Raw.weight]; omega
  unfold run sessionRunRaw sessionBootRaw sessionBootRawAt checkClosedWeighted
  rw [ite_eq_left hw]
  rfl

def delta (s l r : Int) : Raw := .mul (.litInt s) (.sub (.litInt r) (.litInt l))
theorem deltaOk (s l r : Int) (hs : s = 1 ∨ s = 2)
    (hl : l = 0 ∨ l = 1) (hr : r = 0 ∨ r = 1) :
    run 5 (delta s l r) = some (s*(r-l)) := by
  rcases hs with rfl|rfl <;> rcases hl with rfl|rfl <;> rcases hr with rfl|rfl <;> rfl

abbrev Digits := Int × Int
def encode (x : Int) : Digits := (x/8-10,x%8)
def decode (p : Digits) := (p.1+10)*8+p.2
def canonical (p : Digits) := 0 ≤ p.2 ∧ p.2 < 8
theorem roundTrip (x : Int) : decode (encode x) = x := by
  simp [decode,encode]; omega

def carry (t : Int) : Int := if t < 0 then -1 else if 7 < t then 1 else 0
def adjust (t : Int) : Int := if t < 0 then 8 else if 7 < t then -8 else 0

def advance (p : Digits) (d : Int) : Option Digits := do
  let t ← run 3 (plus p.2 d)
  let lo ← run 3 (plus t (adjust t))
  let hi ← run 3 (plus p.1 (carry t))
  return (hi,lo)

theorem advanceOk (p : Digits) (d : Int) (hc : canonical p)
    (hx : 0 ≤ decode p ∧ decode p ≤ 152) (hd : -2 ≤ d ∧ d ≤ 2) :
    advance p d = some (encode (decode p+d)) := by
  unfold canonical at hc
  unfold decode at hx
  have ha : (adjust (p.2+d)).natAbs ≤ 8 := by unfold adjust; (repeat' first | split) <;> decide
  have hb : (carry (p.2+d)).natAbs ≤ 1 := by unfold carry; (repeat' first | split) <;> decide
  unfold advance
  rw [addOk _ _ (by omega)]
  simp only [bind, Option.bind]
  rw [addOk _ _ (by omega)]
  rw [addOk _ _ (by omega)]
  simp [encode,decode,carry,adjust]
  (repeat' first | split) <;> omega

def config (m s : Int) := (m = 152 ∨ m = 100) ∧ (s = 1 ∨ s = 2)
def valid (m s : Int) (p : Digits) (l r : Int) :=
  config m s ∧ canonical p ∧ 0 ≤ decode p ∧ decode p ≤ m ∧
  (l = 0 ∨ l = 1) ∧ (r = 0 ∨ r = 1)
instance (m s : Int) (p : Digits) (l r : Int) : Decidable (valid m s p l r) := by
  unfold valid config canonical; infer_instance

def reset (x : Int) : Option Digits := do
  let h ← run 1 (.litInt (encode x).1)
  let l ← run 1 (.litInt (encode x).2)
  return (h,l)

-- Lexicographic routing. No decoding or addition to form a successor.
def clip (m : Int) (q : Digits) : Option Digits :=
  if q.1 < -10 then reset 0
  else if (encode m).1 < q.1 ∨ ((encode m).1 = q.1 ∧ (encode m).2 < q.2)
    then reset m else some q

theorem clipOk (m y : Int) (hm : m = 152 ∨ m = 100) :
    clip m (encode y) = some (encode (max 0 (min m y))) := by
  have z : reset 0 = some (encode 0) := by rfl
  have e : reset m = some (encode m) := by rcases hm with rfl|rfl <;> rfl
  unfold clip
  rw [z,e]
  split
  · rename_i h; simp [encode] at h; rw [show max 0 (min m y) = 0 by omega]
  · rename_i h; split
    · rename_i k; simp [encode] at h k; rw [show max 0 (min m y) = m by omega]
    · rename_i k; simp [encode] at h k; rw [show max 0 (min m y) = y by omega]

def tick (m s : Int) (p : Digits) (l r : Int) : Option Digits :=
  if valid m s p l r then do
    let d ← run 5 (delta s l r)
    let q ← advance p d
    clip m q
  else none

def spec (m s x l r : Int) := max 0 (min m (x+s*(r-l)))
theorem correct {m s p l r} (h : valid m s p l r) :
    tick m s p l r = some (encode (spec m s (decode p) l r)) := by
  unfold tick
  rw [ite_eq_left h]
  obtain ⟨⟨hm,hs⟩,hc,hx,hu,hl,hr⟩ := h
  rw [deltaOk s l r hs hl hr]
  have hd : -2 ≤ s*(r-l) ∧ s*(r-l) ≤ 2 := by rcases hs with rfl|rfl <;> omega
  change (advance p (s*(r-l))).bind (clip m) = _
  rw [advanceOk _ _ hc (by omega) hd]
  exact clipOk _ _ hm

theorem rejected {m s p l r} (h : ¬ valid m s p l r) :
    tick m s p l r = none := by simp [tick,h]

theorem preserved {m s p l r q} (h : tick m s p l r = some q) :
    canonical q ∧ 0 ≤ decode q ∧ decode q ≤ m ∧
    decode q = spec m s (decode p) l r := by
  by_cases v : valid m s p l r
  · rw [correct v] at h
    cases h
    rw [roundTrip]
    have hm := v.1.1
    simp only [canonical,encode,spec]
    refine ⟨⟨by omega, by omega⟩,by omega,by omega,True.intro⟩
  · rw [rejected v] at h; contradiction

theorem signed {m s p l r} (h : valid m s p l r) :
    (Int16.ofInt (decode p) + Int16.ofInt s *
      (Int16.ofInt r - Int16.ofInt l)).toInt = decode p + s*(r-l) ∧
    -2 ≤ s*(r-l) ∧ s*(r-l) ≤ 2 ∧ -1 ≤ r-l ∧ r-l ≤ 1 := by
  obtain ⟨⟨hm,hs⟩,_,hx,hu,hl,hr⟩ := h
  rw [← Int16.ofInt_sub, ← Int16.ofInt_mul, ← Int16.ofInt_add]
  rcases hs with rfl|rfl <;> constructor
  all_goals first | apply Int16.toInt_ofInt_of_le <;> omega | omega

-- Reserve worst case per attempted tick. No partial publication.
def batch (m s : Int) (p : Digits) (xs : List (Int × Int)) (fuel : Nat) :
    Option (Digits × Nat) :=
  match xs with
  | [] => some (p,fuel)
  | (l,r)::rest => if fuel < 16 then none else do
    let q ← tick m s p l r
    batch m s q rest (fuel-16)

theorem ledger {m s xs p q b u} (h : batch m s p xs b = some (q,u)) :
    b = u + 16*xs.length ∧
    decode q = xs.foldl (fun x a => spec m s x a.1 a.2) (decode p) := by
  induction xs generalizing p b with
  | nil => simp [batch] at h; simp [h]
  | cons a xs ih =>
    obtain ⟨l,r⟩ := a
    simp only [batch] at h
    split at h
    · contradiction
    · cases he : tick m s p l r with
      | none => simp [he] at h
      | some t =>
        simp [he] at h
        obtain ⟨cost,out⟩ := ih h
        rw [(preserved he).2.2.2] at out
        simp only [List.length_cons,List.foldl_cons]
        exact ⟨by omega,out⟩

example : sessionBootRaw (.var 0) = none := by rfl
example : sessionBootRaw (plus 17 1) = none := by rfl
example : run 3 (plus 16 1) = some 17 := by rfl
example : run 2 (plus 1 1) = none := by rfl
example : run 3 (plus 9 (-8)) = some 1 := by rfl
example : sessionBootRaw (.add (.litBool true) (.litInt 0)) = none := by rfl
example : run 1 (.litInt 19) = some 19 := by rfl
example : sessionBootRaw (.litInt 20) = none := by rfl
example : tick 152 1 (0,8) 1 0 = none := by decide
example : batch 152 1 (encode 7) [(0,1),(1,0)] 31 = none := by decide

#print axioms correct
#print axioms signed
#print axioms rejected
#print axioms preserved
#print axioms ledger

theorem exhausted (st : KernelState) (h : st.ready = []) (q n b : Nat) :
    runBudget q n b st = (st,0) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    cases b with
    | zero => rfl
    | succ b =>
      have ht (a : Nat) : AxiomVM.Kernel.tick a st = st := by
        simp [AxiomVM.Kernel.tick,h]
      simp [runBudget,ht,tickUsed,h,ih]

theorem enough {m s : Int} (cfg : config m s) (xs : List (Int × Int))
    (keys : ∀ a ∈ xs, (a.1 = 0 ∨ a.1 = 1) ∧ (a.2 = 0 ∨ a.2 = 1))
    (p : Digits) (hc : canonical p) (hx : 0 ≤ decode p ∧ decode p ≤ m)
    (b : Nat) (hb : 16*xs.length ≤ b) :
    ∃ q, batch m s p xs b = some (q,b-16*xs.length) := by
  induction xs generalizing p b with
  | nil => exact ⟨p,by simp [batch]⟩
  | cons a xs ih =>
    obtain ⟨l,r⟩ := a
    have k := keys (l,r) (by simp)
    have e := correct (m := m) (s := s) (p := p) (l := l) (r := r)
      ⟨cfg,hc,hx.1,hx.2,k.1,k.2⟩
    have v := preserved e
    simp only [List.length_cons] at hb
    obtain ⟨q,hq⟩ := ih (fun t ht => keys t (by simp [ht])) _ v.1
      ⟨v.2.1,v.2.2.1⟩ (b-16) (by omega)
    refine ⟨q,?_⟩
    simp [batch,show ¬ b < 16 by omega,e,hq]
    <;> omega

#print axioms exhausted
#print axioms enough

def sourceIR (m s : Int) : Expr [.int,.int,.int] .int :=
  let y := Expr.add (Γ := [.int,.int,.int]) (.var .zero)
    (.mul (.litInt s) (.sub (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  .ite (.lt y (.litInt 0)) (.litInt 0)
    (.ite (.lt (.litInt m) y) (.litInt m) y)

def convert (src : Expr [.int,.int,.int] .int) (m s : Int) (p : Digits) (l r : Int) :=
  if src.erase = (sourceIR m s).erase then tick m s p l r else none

theorem refinement {m s p l r} (h : valid m s p l r) :
    convert (sourceIR m s) m s p l r =
      some (encode ((sourceIR m s).eval (.cons (decode p) (.cons l (.cons r .nil))))) := by
  have hm := h.1.1
  simp only [convert,ite_true,correct h]
  by_cases a : decode p + s * (r-l) < 0 <;> by_cases b : m < decode p + s * (r-l) <;>
    simp [sourceIR, Expr.eval, Var.lookup, spec, a, b, Int.max_def, Int.min_def] <;> grind

example : convert (.litInt 0) 152 1 (encode 0) 0 1 = none := by decide
#print axioms refinement
end MotionDigits
