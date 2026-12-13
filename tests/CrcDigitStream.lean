import AxiomVM.SessionEntry

namespace CrcDigitStream
open AxiomLang AxiomVM AxiomVM.Kernel

-- Independent literal calls. The digit filter and framing are test observers.
def observe (x : Int) (fuel : Nat) : Option Int × Nat :=
  match sessionRunRaw 1 1 fuel (.litInt x) with
  | none => (none, 0)
  | some (s,u) =>
    match s.ready, s.trapped, s.finished with
    | [], [], [(1,[.int v])] => (if 0 ≤ v ∧ v < 16 then some v else none, u)
    | _, _, _ => (none,u)

theorem literal (x : Int) (hx : 0 ≤ x ∧ x < 16) :
    observe x 1 = (some x,1) := by
  have w : x.natAbs + 1 ≤ 20 := by omega
  unfold observe sessionRunRaw sessionBootRaw sessionBootRawAt
  simp only [checkClosedWeighted, Raw.weight, sessionCap, w, ite_true]
  change ((if 0 ≤ x ∧ x < 16 then some x else none),1) = (some x,1)
  rw [ite_eq_left hx]

theorem capped (x : Int) (f : Nat) : (observe x f).2 ≤ f := by
  unfold observe sessionRunRaw
  cases sessionBootRaw (.litInt x) with
  | none => exact Nat.zero_le _
  | some s =>
    have h : (runBootSession 1 1 f s).2 ≤ f :=
      runBudget_spent_le_budget 1 1 f s.rs.st
    cases e : runBootSession 1 1 f s with
    | mk st u =>
      rw [e] at h
      simp only [Option.map_some, e]
      split <;> exact h

structure Trace where
  digits : List Int
  pending : List Int
  left : Nat
  spent : Nat
  failed : Bool
  deriving DecidableEq

-- Stop before admission at zero credit. Failure is terminal, even if unbilled.
def drain : List Int → Nat → Trace
  | [], f => ⟨[],[],f,0,false⟩
  | x::xs, 0 => ⟨[],x::xs,0,0,false⟩
  | x::xs, f+1 =>
    let (v,u) := observe x 1
    match v with
    | none => ⟨[],xs,f+1-u,u,true⟩
    | some n =>
      let t := drain xs (f+1-u)
      {t with digits := n::t.digits, spent := u+t.spent}

theorem conserved (xs : List Int) (f : Nat) :
    (drain xs f).left + (drain xs f).spent = f := by
  induction xs generalizing f with
  | nil => simp [drain]
  | cons x xs ih =>
    cases f with
    | zero => rfl
    | succ f =>
      generalize e : observe x 1 = p
      obtain ⟨v,u⟩ := p
      have h := capped x 1
      rw [e] at h
      specialize ih (f+1-u)
      cases v <;> simp only [drain,e] <;> omega

def Valid (xs : List Int) := ∀ x ∈ xs, 0 ≤ x ∧ x < 16

theorem prefixExact (xs : List Int) (f : Nat) (ok : Valid xs) :
    drain xs f = ⟨xs.take f, xs.drop f, f-xs.length, min f xs.length,false⟩ := by
  induction xs generalizing f with
  | nil => simp [drain]
  | cons x xs ih =>
    cases f with
    | zero => simp [drain]
    | succ f =>
      have hx := literal x (ok x (by simp))
      have ht := ih f (fun y hy => ok y (by simp [hy]))
      simp [drain,hx,ht,Nat.add_comm, Nat.succ_min_succ]

-- Count is supplied by the caller. Never return a partial frame.
def frame : Nat → List Int → Option (List Int)
  | 0, [] => some []
  | n+1, h::l::xs => (frame n xs).map ((16*h+l) :: ·)
  | _, _ => none

def finish (count : Nat) (t : Trace) : Option (List Int) :=
  if t.failed || !t.pending.isEmpty then none else frame count t.digits

def resume (t : Trace) (credit : Nat) : Trace :=
  if t.failed then t else
  let r := drain t.pending (t.left + credit)
  {r with digits := t.digits ++ r.digits, spent := t.spent + r.spent}

theorem resumeExact (xs : List Int) (a b : Nat) (ok : Valid xs) :
    resume (drain xs a) b = drain xs (a+b) := by
  have hv : Valid (xs.drop a) := fun x hx => ok x (List.mem_of_mem_drop hx)
  rw [prefixExact xs a ok, prefixExact xs (a+b) ok]
  simp only [resume, Bool.false_eq_true, ↓reduceIte, prefixExact _ _ hv,
    List.length_drop, List.drop_drop, List.take_add]
  by_cases h : a ≤ xs.length
  · simp [Nat.sub_eq_zero_of_le h] <;> omega
  · have e : xs.drop a = [] := List.drop_eq_nil_of_le (by omega)
    simp [← List.drop_drop,e] <;> omega

theorem fixed (xs : List Int) (ok : Valid xs) (n : xs.length = 2048) :
    drain xs 2047 = ⟨xs.take 2047,xs.drop 2047,0,2047,false⟩ ∧
    finish 1024 (drain xs 2047) = none ∧
    drain xs 2048 = ⟨xs,[],0,2048,false⟩ ∧
    drain xs 2049 = ⟨xs,[],1,2048,false⟩ := by
  have h : (xs.drop 2047).isEmpty = false := by
    simp [n]
  simp [finish, prefixExact xs _ ok,n,h,List.take_of_length_le, List.drop_eq_nil_of_le]

theorem swap (h l : Int) :
    frame 1 [h,l] = frame 1 [l,h] ↔ h = l := by
  simp [frame]
  omega

def flatten : List (Int × Int) → List Int
  | [] => []
  | (h,l)::ps => h::l::flatten ps

theorem ordered (ps : List (Int × Int)) (ok : Valid (flatten ps))
    (f : Nat) (enough : 2 * ps.length ≤ f) :
    finish ps.length (drain (flatten ps) f) =
      some (ps.map fun p => 16*p.1 + p.2) := by
  have len : (flatten ps).length = 2 * ps.length := by
    clear ok enough
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [flatten,ih] <;> omega
  have le : (flatten ps).length ≤ f := by omega
  rw [prefixExact _ _ ok]
  simp only [finish,List.take_of_length_le le,List.drop_eq_nil_of_le le]
  change frame ps.length (flatten ps) = _
  clear ok enough len le
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [flatten,frame,ih]

def checkFrame (n : Nat) (xs : List Int) := finish n (drain xs xs.length)

theorem orderCases :
    checkFrame 1 [0,1] = some [1] ∧ checkFrame 1 [1,0] = some [16] ∧
    checkFrame 1 [10,10] = some [170] ∧ checkFrame 1 [15,15] = some [255] ∧
    checkFrame 2 [1,2,3,4] = some [18,52] ∧
    checkFrame 2 [1,3,3,4] = some [19,52] ∧
    checkFrame 2 [3,4,1,2] = some [52,18] := by decide

theorem sizeCases :
    checkFrame 0 [] = some [] ∧ checkFrame 1 [] = none ∧
    checkFrame 1 [1] = none ∧ checkFrame 2 [1,3,4] = none ∧
    checkFrame 2 [1,2] = none ∧ checkFrame 2 [1,2,1,2,3,4] = none ∧
    checkFrame 1 [1,2,3] = none ∧ checkFrame 1 [1,2,3,4] = none := by decide

theorem refusals :
    observe (-1) 1 = (none,1) ∧ observe 16 1 = (none,1) ∧
    observe 19 1 = (none,1) ∧ observe 20 1 = (none,0) ∧
    (sessionRunRaw 1 1 1 (.litInt 20)).isNone = true ∧
    drain [1,16,3] 3 = ⟨[1],[3],1,2,true⟩ ∧
    drain [1,20,3] 3 = ⟨[1],[3],2,1,true⟩ ∧
    finish 1 (drain [1,2,16] 3) = none := by decide

theorem interrupted :
    drain [1,2] 0 = ⟨[],[1,2],0,0,false⟩ ∧
    drain [1,2] 1 = ⟨[1],[2],0,1,false⟩ ∧
    finish 1 (drain [1,2] 1) = none ∧
    resume (drain [1,2] 1) 0 = drain [1,2] 1 ∧
    resume (drain [1,2] 1) 1 = ⟨[1,2],[],0,2,false⟩ ∧
    finish 1 (resume (drain [1,2] 1) 1) = some [18] ∧
    drain [1,2] 3 = ⟨[1,2],[],1,2,false⟩ ∧
    (observe 1 1).2 + (observe 2 1).2 > 1 := by decide

-- Separate product check: restore the actual ready state after a zero budget run.
def idleThenRun : Bool := Id.run do
  let some (st,u) := sessionRunRaw 1 1 0 (.litInt 15) | return false
  let [p] := st.ready | return false
  let some s := bootSession st | return false
  let (st',v) := runBootSession 1 1 1 s
  return decide (u = 0 ∧ p.code = [.pushInt 15] ∧ p.stack = [] ∧
    v = 1 ∧ st'.finished = [(1,[.int 15])] ∧ st'.ready = [] ∧ st'.trapped = [])

theorem restored : idleThenRun = true := by decide

#print axioms literal
#print axioms capped
#print axioms conserved
#print axioms prefixExact
#print axioms resumeExact
#print axioms fixed
#print axioms ordered
#print axioms swap
#print axioms orderCases
#print axioms sizeCases
#print axioms refusals
#print axioms interrupted
#print axioms restored
end CrcDigitStream

namespace CrcDigitStream
open AxiomLang AxiomVM AxiomVM.Kernel

-- One Raw is a different protocol. Pin the cap before drawing conclusions.
theorem directTooHeavy (h l : Int) :
    sessionBootRaw (.add (.mul (.litInt 16) (.litInt h)) (.litInt l)) = none := by
  unfold sessionBootRaw
  apply sessionBootRawAt_none_of_tooHeavy
  simp [sessionCap, Raw.weight]
  <;> omega

def factored (h l : Int) : Raw :=
  .add (.mul (.mul (.litInt 4) (.litInt 4)) (.litInt h)) (.litInt l)

def single (h l : Int) :=
  (sessionRunRaw 7 1 7 (factored h l)).map fun (s,u) => (s.finished,u)

theorem singleBoundary :
    (factored 1 3).weight = 19 ∧ single 1 3 = some ([(1,[.int 19])],7) ∧
    (factored 1 4).weight = 20 ∧ single 1 4 = some ([(1,[.int 20])],7) ∧
    single 4 1 = some ([(1,[.int 65])],7) ∧
    (factored 1 5).weight = 21 ∧ single 1 5 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms directTooHeavy
#print axioms singleBoundary
end CrcDigitStream
