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

namespace CrcDigitStream.BoundInput

-- One immutable reference from outside the received frame.
-- Slot 2*i is high, 2*i+1 low. No slot is assigned by sorting the wire.
abbrev Ref := List (Fin 16 × Fin 16)
abbrev Wire := List (Int × Nat)
def pairs (r : Ref) : List (Int × Int) :=
  r.map fun p => (Int.ofNat p.1.val, Int.ofNat p.2.val)
def digits (r : Ref) := flatten (pairs r)
def wire (r : Ref) : Wire := (digits r).zipIdx
def bytes (r : Ref) := (pairs r).map fun p => 16*p.1 + p.2

theorem valid (r : Ref) : Valid (digits r) := by
  induction r with
  | nil => simp [Valid, digits, pairs, flatten]
  | cons p r ih =>
    change Valid (Int.ofNat p.1.val :: Int.ofNat p.2.val :: digits r)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with h|h|h
    · subst x; simp; omega
    · subst x; simp; omega
    · exact ih x h

theorem size (r : Ref) : (digits r).length = 2*r.length := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    change (Int.ofNat p.1.val :: Int.ofNat p.2.val :: digits r).length = _
    simp only [List.length_cons]
    omega

-- Reject before any VM call. The caller retains unoffered credit.
def start (r : Ref) (w : Wire) (f : Nat) : Option Trace :=
  if w = wire r then some (drain (w.map Prod.fst) f) else none

def more (t : Trace) : List Nat → Trace
  | [] => t
  | b::bs => more (resume t b) bs

def run (r : Ref) (w : Wire) (f : Nat) (bs : List Nat) :=
  (start r w f).map (more · bs)

theorem batches (r : Ref) (f : Nat) (bs : List Nat) :
    more (drain (digits r) f) bs = drain (digits r) (f + bs.sum) := by
  induction bs generalizing f with
  | nil => simp [more]
  | cons b bs ih =>
    simp only [more, resumeExact _ _ _ (valid r), ih, List.sum_cons, Nat.add_assoc]

theorem canonical (r : Ref) (f : Nat) (bs : List Nat) :
    run r (wire r) f bs = some (drain (digits r) (f + bs.sum)) := by
  simp [run, start, wire, batches]

theorem reject (r : Ref) (w : Wire) (f : Nat) (bs : List Nat) :
    run r w f bs = none ↔ w ≠ wire r := by
  by_cases h : w = wire r <;> simp [run,start,h]

theorem ledger (r : Ref) (w : Wire) (f : Nat) (bs : List Nat) (t : Trace)
    (h : run r w f bs = some t) :
    w = wire r ∧ t.left + t.spent = f + bs.sum ∧
    t.spent = min (f + bs.sum) (2*r.length) ∧
    t.digits ++ t.pending = digits r ∧ t.digits.length = t.spent := by
  have eq : w = wire r := by
    apply Decidable.byContradiction; intro ne
    rw [(reject _ _ _ _).mpr ne] at h
    contradiction
  subst w
  rw [canonical, Option.some.injEq] at h
  subst t
  refine ⟨rfl, conserved _ _, ?_⟩
  rw [prefixExact _ _ (valid r)]
  simp [size]

theorem complete (r : Ref) (w : Wire) (f : Nat) (bs : List Nat) (out : List Int) :
    (run r w f bs).bind (finish r.length) = some out ↔
      w = wire r ∧ 2*r.length ≤ f + bs.sum ∧ out = bytes r := by
  by_cases eq : w = wire r
  · subst w
    rw [canonical, Option.bind_some]
    by_cases enough : 2*r.length ≤ f + bs.sum
    · have k := ordered (pairs r) (valid r) (f + bs.sum) (by simpa [pairs] using enough)
      rw [show (pairs r).length = r.length by simp [pairs]] at k
      change finish r.length (drain (digits r) _) = some (bytes r) at k
      rw [k]
      simp [enough, eq_comm]
    · have pending : ((digits r).drop (f + bs.sum)).isEmpty = false := by
        simp [size, enough]
      simp [finish, prefixExact _ _ (valid r), pending, enough]
  · rw [(reject _ _ _ _).mpr eq]
    simp [eq]

#print axioms complete
#print axioms ledger
end CrcDigitStream.BoundInput

namespace CrcDigitStream.BoundInput
def sample : Ref := [(1,2),(3,4)]
def read (w : Wire) (f : Nat := 4) (bs : List Nat := []) :=
  (run sample w f bs).bind (finish 2)

theorem positionTests :
    read [(1,0),(2,1),(3,2),(4,3)] = some [18,52] ∧
    read [(2,0),(1,1),(3,2),(4,3)] = none ∧
    read [(3,0),(4,1),(1,2),(2,3)] = none ∧
    read [(1,0),(3,1),(3,2),(4,3)] = none ∧
    read [(1,0),(2,1),(2,1),(4,3)] = none ∧
    read [(1,0),(2,1),(3,2)] = none ∧
    read [(1,0),(2,1)] = none ∧
    read [(1,0),(2,1),(3,2),(4,3),(5,4)] = none ∧
    read [] = none ∧
    start [(10,10)] [(10,1),(10,0)] 2 = none ∧
    start [(10,10)] [(10,0),(10,0)] 2 = none ∧
    start [(10,10)] [(10,0),(10,1)] 2 = some ⟨[10,10],[],0,2,false⟩ ∧
    start [(0,0)] [(16,0),(0,1)] 2 = none ∧
    start [(0,0)] [(-1,0),(0,1)] 2 = none := by
  repeat' apply And.intro
  all_goals decide

theorem splitTests :
    (run [] [] 0 []).bind (finish 0) = some [] ∧
    run sample (wire sample) 0 [1,0] = some ⟨[1],[2,3,4],0,1,false⟩ ∧
    read (wire sample) 1 [0,2] = none ∧
    read (wire sample) 1 [0,2,1] = some [18,52] ∧
    run sample (wire sample) 1 [0,2,2] = some ⟨[1,2,3,4],[],1,4,false⟩ ∧
    (run [(15,15)] [(15,0),(15,1)] 1 [1]).bind (finish 1) = some [255] ∧
    (factored 0 5).weight = 20 ∧ single 0 5 = some ([(1,[.int 5])],7) ∧
    (factored 0 6).weight = 21 ∧ single 0 6 = none := by
  repeat' apply And.intro
  all_goals decide

theorem fixedReady (r : Ref) (n : r.length = 1024) :
    (run r (wire r) 2047 []).bind (finish 1024) = none ∧
    (run r (wire r) 2047 [1]).bind (finish 1024) = some (bytes r) ∧
    run r (wire r) 2049 [] = some ⟨digits r,[],1,2048,false⟩ := by
  obtain ⟨_,a,_,b⟩ := fixed _ (valid r) (by rw [size,n])
  refine ⟨?_,?_,?_⟩
  · rw [canonical, Option.bind_some]
    exact a
  · rw [← n, complete]
    simp [n]
  · rw [canonical]
    exact congrArg some b

theorem lowCollision :
    (0x65842ca9 : Nat) % 32768 = 11433 ∧
    (0xe3282ca9 : Nat) % 32768 = 11433 ∧
    (0x65842ca9 : UInt32) ≠ 0xe3282ca9 := by decide

#print axioms fixedReady
#print axioms positionTests
#print axioms splitTests
#print axioms lowCollision
end CrcDigitStream.BoundInput

namespace CrcDigitStream.BoundInput.Pinned

-- The reference and total credit are supplied by an independent owner.
-- Reconstruct the expected fields without repeating any VM call.
def checkpoint (r : Ref) (paid : Nat) : Trace :=
  let ds := digits r
  ⟨ds.take paid, ds.drop paid, paid - ds.length, min paid ds.length, false⟩

def checkedMore (r : Ref) (paid : Nat) (t : Trace) (bs : List Nat) : Option Trace :=
  if t = checkpoint r paid then some (more t bs) else none

theorem checked (r : Ref) (paid : Nat) (t : Trace) (bs : List Nat) :
    checkedMore r paid t bs =
      if t = drain (digits r) paid then some (drain (digits r) (paid + bs.sum))
      else none := by
  have h : checkpoint r paid = drain (digits r) paid :=
    (prefixExact _ _ (valid r)).symm
  unfold checkedMore
  rw [h]
  split
  · subst t; rw [batches]
  · rfl

def accept (r : Ref) (w : Wire) (f : Nat) (bs : List Nat) :=
  (start r w f).bind fun t => checkedMore r f t bs

theorem same (r : Ref) (w : Wire) (f : Nat) (bs : List Nat) :
    accept r w f bs = run r w f bs := by
  by_cases h : w = wire r
  · subst w
    rw [canonical]
    have k : start r (wire r) f = some (drain (digits r) f) := by
      simp [start,wire]
    simp [accept,k,checked]
  · simp [accept,run,start,h]

-- Reflected CRC-32, computed outside the VM on finished bytes only.
def rounds : Nat → UInt32 → UInt32
  | 0, c => c
  | k+1, c => rounds k ((c >>> 1) ^^^ (if c &&& 1 = 1 then 0xedb88320 else 0))

def crc (xs : List Int) : UInt32 :=
  (xs.foldl (fun c x => rounds 8 (c ^^^ x.toNat.toUInt32)) 0xffffffff) ^^^ 0xffffffff

def result (r : Ref) (w : Wire) (f : Nat) (bs : List Nat) :=
  ((accept r w f bs).bind (finish r.length)).map fun xs => (xs,crc xs)

theorem exactResult (r : Ref) (w : Wire) (f : Nat) (bs : List Nat)
    (xs : List Int) (v : UInt32) :
    result r w f bs = some (xs,v) ↔
      w = wire r ∧ 2*r.length ≤ f + bs.sum ∧ xs = bytes r ∧ v = crc xs := by
  unfold result
  rw [same,Option.map_eq_some_iff]
  simp only [complete,Prod.mk.injEq]
  constructor
  · rintro ⟨y,⟨a,b,c⟩,d,e⟩
    rw [d] at c e
    exact ⟨a,b,c,e.symm⟩
  · rintro ⟨a,b,c,e⟩
    exact ⟨xs,⟨a,b,c⟩,rfl,e.symm⟩

theorem account (r : Ref) (w : Wire) (f : Nat) (bs : List Nat) (t : Trace)
    (h : accept r w f bs = some t) :
    w = wire r ∧ t.left + t.spent = f + bs.sum ∧
    t.spent = min (f + bs.sum) (2*r.length) ∧
    t.digits ++ t.pending = digits r ∧ t.digits.length = t.spent := by
  rw [same] at h
  exact ledger _ _ _ _ _ h

-- Independent wire constants. The caller of pinned cannot select a reference.
def fixedRef : Ref := [(1,2),(3,4)]
def normal : Wire := [(1,0),(2,1),(3,2),(4,3)]
def swapped : Wire := [(3,0),(4,1),(1,2),(2,3)]
def pinned := result fixedRef
def half : Trace := ⟨[1],[2,3,4],0,1,false⟩

theorem guards :
    start fixedRef swapped 4 = none ∧
    start fixedRef [(1,1),(2,0),(3,2),(4,3)] 4 = none ∧
    start fixedRef [(2,1),(1,0),(3,2),(4,3)] 4 = none ∧
    start fixedRef [(2,0),(1,1),(3,2),(4,3)] 4 = none ∧
    start fixedRef [(1,0),(3,1),(3,2),(4,3)] 4 = none ∧
    start fixedRef [(1,0),(2,1),(2,1),(4,3)] 4 = none ∧
    start fixedRef [(1,0),(2,1),(3,2)] 4 = none ∧
    start fixedRef (normal ++ normal) 8 = none ∧
    start fixedRef [] 0 = none ∧
    start fixedRef normal 1 = some half ∧
    checkedMore fixedRef 1 half [0] = some half ∧
    checkedMore fixedRef 1 {half with digits := [2]} [3] = none ∧
    checkedMore fixedRef 1 {half with pending := [4,3,2]} [3] = none ∧
    checkedMore fixedRef 1 {half with left := 1} [3] = none ∧
    checkedMore fixedRef 1 {half with spent := 0} [3] = none ∧
    checkedMore fixedRef 1 {half with failed := true} [3] = none ∧
    checkedMore fixedRef 2 half [3] = none ∧
    checkedMore fixedRef 1 half [2] = some ⟨[1,2,3],[4],0,3,false⟩ ∧
    checkedMore fixedRef 1 half [0,2,1] = some ⟨[1,2,3,4],[],0,4,false⟩ ∧
    checkedMore fixedRef 1 half [4] = some ⟨[1,2,3,4],[],1,4,false⟩ := by
  repeat' apply And.intro
  all_goals decide

set_option maxRecDepth 4096 in
theorem vectors :
    pinned swapped 4 [] = none ∧
    pinned normal 1 [2] = none ∧
    pinned normal 1 [0,2,1] = some ([18,52],0x18999699) ∧
    pinned normal 5 [] = some ([18,52],0x18999699) ∧
    result [(3,4),(1,2)] swapped 4 [] = some ([52,18],0x094a9040) ∧
    result [] [] 0 [] = some ([],0) ∧
    result [(15,15)] [(15,0),(15,1)] 1 [1] = some ([255],0xff000000) := by
  repeat' apply And.intro
  all_goals decide

#print axioms checked
#print axioms same
#print axioms account
#print axioms exactResult
#print axioms guards
#print axioms vectors
end CrcDigitStream.BoundInput.Pinned
