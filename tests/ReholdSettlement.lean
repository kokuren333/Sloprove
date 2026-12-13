import AxiomProofs.ResumeProvenance
import AxiomVM.SessionEntry
import AxiomProofs.CompileDepthTail

/- Comparison only. Unlike CompletionReserve, no future work is reserved.
   A grant is a trusted input, scoped to the same immutable program.
   Only commit publishes a value. A dropped VM result is diagnostic. -/
namespace ReholdSettlement
open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.CompileDepthTail

inductive Policy | full | refund | close deriving DecidableEq, Repr
inductive Op
  | retry (generation bound quantum : Nat)
  | resume (generation bound : Nat)
  | grant (generation : Nat)
inductive Event
  | deny | hold | grant | trap (t : Trap) | abort (t : Trap)
  | drop (v : List Value) | commit (v : List Value)
  deriving DecidableEq, Repr

def wins : Event → Nat | .commit _ => 1 | _ => 0
def grants : Event → Nat | .grant => 1 | _ => 0

structure Held where
  code : List Instr
  stack : List Value
  used : Nat

structure Slot (c : List Instr) where
  g : Nat
  b : Nat
  k : Option Held
  origin : ∀ h, k = some h →
    ∃ q, execPartial b [] q c [] = .suspended h.code h.stack h.used

variable {c : List Instr}
def live (s : Slot c) := s.k.isSome.toNat
def shut (s : Slot c) (b : Nat) : Slot c := ⟨s.g+1,b,none,by simp⟩

structure Step (s : Slot c) (f : Nat) where
  next : Slot c
  event : Event
  fee : Nat
  work : Nat
  ok : work ≤ fee ∧ fee ≤ f ∧ next.b ≤ s.b ∧
    wins event + live next ≤ live s + grants event

def deny (s : Slot c) (f : Nat) : Step s f :=
  ⟨s,.deny,0,0,by simp [wins,grants]⟩

def act (p : Policy) (s : Slot c) (f : Nat) : Op → Step s f
  | .grant g =>
    if g = s.g ∧ s.k.isSome = false then
      match z : execPartial s.b [] 0 c [] with
      | .suspended r a u =>
        ⟨⟨s.g+1,s.b,some ⟨r,a,u⟩,by
            intro h e
            cases e
            exact ⟨0,z⟩⟩,.grant,0,0,by simp [wins,grants,live]⟩
      | _ => deny s f
    else deny s f
  | .retry g b q =>
    if h : g = s.g ∧ b ≤ s.b ∧ s.k.isSome = true ∧ q ≤ f then
      have w := execPartial_used_le b [] q c []
      match z : execPartial b [] q c [] with
      | .suspended r a u =>
        ⟨⟨s.g+1,b,some ⟨r,a,u⟩,by
            intro k e
            cases e
            exact ⟨q,z⟩⟩,.hold,(if p = .full then q else u),u,by
          simp [z,Partial.used] at w
          simp [wins,grants,live,h.2.2.1]
          split <;> omega⟩
      | .trapped t u =>
        ⟨s,.trap t,(if p = .full then q else u),u,by
          simp [z,Partial.used] at w
          simp [wins,grants]
          split <;> omega⟩
      | .done v u =>
        if p = .close then
          ⟨shut s b,.commit v,u,u,by
            simp [z,Partial.used] at w
            simp [wins,grants,shut,live,h.2.2.1]
            omega⟩
        else
          ⟨s,.drop v,(if p = .full then q else u),u,by
            simp [z,Partial.used] at w
            simp [wins,grants]
            split <;> omega⟩
    else deny s f
  | .resume g b =>
    match z : s.k with
    | none => deny s f
    | some k =>
      if h : g = s.g ∧ b = s.b ∧
          (k.stack.length : Int) + peakDepth k.code ≤ (s.b : Int) ∧
          k.code.length ≤ f then
        have w := execPartial_used_le s.b [] k.code.length k.code k.stack
        match y : execPartial s.b [] k.code.length k.code k.stack with
        | .done v u =>
          ⟨shut s s.b,.commit v,u,u,by
            simp [y,Partial.used] at w
            simp [wins,grants,shut,live,z]
            omega⟩
        | .trapped t u =>
          ⟨shut s s.b,.abort t,u,u,by
            simp [y,Partial.used] at w
            simp [wins,grants,shut,live,z]
            omega⟩
        | .suspended _ _ u =>
          ⟨s,.hold,u,u,by
            simp [y,Partial.used] at w
            simp [wins,grants]
            omega⟩
      else deny s f

structure Trace (code : List Instr) where
  s : Slot code
  left : Nat
  fees : Nat
  work : Nat
  log : List Event

def run (p : Policy) (s : Slot c) (f : Nat) : Nat → List Op → Trace c
  | 0,_ | _+1,[] => ⟨s,f,0,0,[]⟩
  | n+1,o::os =>
    let d := act p s f o
    let r := run p d.next (f-d.fee) n os
    ⟨r.s,r.left,d.fee+r.fees,d.work+r.work,d.event::r.log⟩

theorem safe (p : Policy) (s : Slot c) (f n : Nat) (os : List Op) :
    let r := run p s f n os
    r.left+r.fees = f ∧ r.work ≤ r.fees ∧ r.s.b ≤ s.b ∧
    r.log.length = min n os.length ∧
    (r.log.map wins).sum + live r.s ≤ live s + (r.log.map grants).sum := by
  induction n generalizing s f os with
  | zero => simp [run]
  | succ n ih =>
    cases os with
    | nil => simp [run]
    | cons o os =>
      have z := (act p s f o).ok
      have w := ih (act p s f o).next (f-(act p s f o).fee) os
      dsimp only at w
      simp only [run,List.length_cons,List.map_cons,List.sum_cons]
      omega

theorem once (p : Policy) (s : Slot c) (f n : Nat) (os : List Op)
    (h : ((run p s f n os).log.map grants).sum = 0) :
    ((run p s f n os).log.map wins).sum ≤ 1 := by
  have z := (safe p s f n os).2.2.2.2
  have w : live s ≤ 1 := by
    unfold live
    cases s.k.isSome <;> decide
  omega

theorem provenance (p : Policy) (s : Slot c) (f n : Nat) (os : List Op)
    (k : Held) (h : (run p s f n os).s.k = some k) :
    ∃ q, execPartial (run p s f n os).s.b [] q c [] =
      .suspended k.code k.stack k.used :=
  (run p s f n os).s.origin k h

#print axioms act
#print axioms safe
#print axioms once
#print axioms provenance

def code : List Instr := [.pushInt 0,.pushInt 0,.add]
def zero := [Value.int 0]
def initial : Slot code :=
  ⟨1,9,some ⟨code.drop 1,zero,1⟩,by
    intro k h
    cases h
    exact ⟨1,rfl⟩⟩

def receiver : Option (List Instr × Nat × List Instr × List Value × Nat) := do
  let bs ← sessionBootRaw (.add (.litInt 0) (.litInt 0))
  let [p] := bs.rs.st.ready | none
  guard (p.env = [] ∧ p.stack = [] ∧ p.maxStack = 9)
  let (st,u) := runBootSession 1 1 3 bs
  let [r] := st.ready | none
  return (p.code,r.maxStack,r.code,r.stack,u)

example : receiver = some (code,9,code.drop 1,zero,1) := by decide
example : execPartial 1 [] 3 code [] = .trapped .stackOverflow 2 := rfl
example : execPartial 2 [] 3 code [] = .done zero 3 := rfl
example : execPartial 9 [] 2 (code.drop 1) zero = .done zero 2 := rfl

def view (r : Trace c) :=
  (r.log,r.left,r.fees,r.work,r.s.g,r.s.b,live r.s)

def matrix := [Policy.full,.refund,.close].flatMap fun p =>
  [1,2].flatMap fun b => [4,5].map fun f =>
    view (run p initial f 2 [.retry 1 b 3,.resume 1 9])

-- Each row records events, balance, fees, work, generation, bound and liveness.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rows : matrix = [
    ([.trap .stackOverflow,.deny],1,3,2,1,9,1),
    ([.trap .stackOverflow,.commit zero],0,5,4,2,9,0),
    ([.drop zero,.deny],1,3,3,1,9,1),
    ([.drop zero,.commit zero],0,5,5,2,9,0),
    ([.trap .stackOverflow,.commit zero],0,4,4,2,9,0),
    ([.trap .stackOverflow,.commit zero],1,4,4,2,9,0),
    ([.drop zero,.deny],1,3,3,1,9,1),
    ([.drop zero,.commit zero],0,5,5,2,9,0),
    ([.trap .stackOverflow,.commit zero],0,4,4,2,9,0),
    ([.trap .stackOverflow,.commit zero],1,4,4,2,9,0),
    ([.commit zero,.deny],1,3,3,2,2,0),
    ([.commit zero,.deny],2,3,3,2,2,0)] := rfl

def edges : List Op :=
  [.retry 1 2 0,.retry 1 2 1,.resume 1 2,.retry 2 9 1,.grant 2,
   .resume 2 2,.retry 3 2 0,.grant 2,.grant 3,.resume 2 2,.resume 4 2]

example : view (run .close initial 6 11 edges) =
    ([.hold,.deny,.deny,.deny,.deny,.commit zero,.deny,.deny,.grant,.deny,
      .commit zero],0,6,6,5,2,0) := by decide
example : view (run .close initial 0 1 [.retry 1 2 0,.retry 2 1 0]) =
    ([.hold],0,0,0,2,2,1) := by decide
-- A successful hold can still fail the subsequent peak check.
example : view (run .close initial 5 2 [.retry 1 1 1,.resume 2 1]) =
    ([.hold,.deny],4,1,1,2,1,1) := by decide
example : view (run .close initial 2 2 [.retry 1 1 3,.resume 1 9]) =
    ([.deny,.commit zero],0,2,2,2,9,0) := by decide

def single : Slot [.pushInt 0] :=
  ⟨1,9,some ⟨[.pushInt 0],[],0⟩,by
    intro k h
    cases h
    exact ⟨0,rfl⟩⟩
example : (sessionBootRaw (.litInt 0)).map
    (fun bs => bs.rs.st.ready.map (·.code)) = some [[.pushInt 0]] := by decide

def tiny (p : Policy) :=
  (run p single 2 2 [.retry 1 1 2,.resume 1 9]).log

def publishDrops : Event → Event
  | .drop v => .commit v
  | e => e

theorem separation :
    tiny .full = [.drop zero,.deny] ∧
    tiny .refund = [.drop zero,.commit zero] ∧
    tiny .close = [.commit zero,.deny] ∧
    ((tiny .refund).map publishDrops).map wins = [1,1] ∧
    (tiny .refund).map grants = [0,0] := by decide

#print axioms rows
#print axioms separation
end ReholdSettlement

namespace ReholdSettlement.Reserved
open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.CompileDepthTail
variable {c : List Instr}

def finish (p : Policy) (s : Slot c) (f : Nat) :=
  (act p s f (.resume s.g s.b)).event

def Fits (s : Slot c) (h : Held) (v : List Value) :=
  (h.stack.length : Int) + peakDepth h.code ≤ (s.b : Int) ∧
  ∃ u, execPartial s.b [] h.code.length h.code h.stack = .done v u

theorem direct (p : Policy) (s : Slot c) (h : Held) (f : Nat) (v : List Value)
    (e : s.k = some h) :
    finish p s f = .commit v ↔ Fits s h v ∧ h.code.length ≤ f := by
  simp only [finish, act, Fits]
  split
  · grind
  · rename_i k ek
    have : k = h := Option.some.inj (ek.symm.trans e)
    subst k
    split
    · split <;> simp_all
    · simp [deny]; grind

theorem unchanged (p : Policy) (s : Slot c) (h : Held) (f K fee : Nat)
    (v : List Value) (e : s.k = some h) (ok : finish p s f = .commit v) :
    (0 < K-1 ∧ finish p s (f-fee) = .commit v) ↔
      2 ≤ K ∧ fee + h.code.length ≤ f := by
  obtain ⟨_,z⟩ := s.origin h e
  have ne := (ResumeProvenance.execPartial_suspended_shape _ _ _ _ _ _ _ _ z).2.2
  have pos := List.length_pos_iff.mpr ne
  rw [direct p s h _ v e] at ok ⊢
  simp only [ok.1, true_and]
  omega

theorem retryFacts (p : Policy) (s : Slot c) (f g b q : Nat) :
    let d := act p s f (.retry g b q)
    (d.event = .hold → ∃ h, d.next.k = some h ∧ d.next.g = s.g+1 ∧
      d.next.b = b ∧ d.fee = q ∧ d.fee + h.code.length = c.length) ∧
    ((∃ t, d.event = .trap t) ∨ (∃ v, d.event = .drop v) → d.next = s) := by
  simp only [act]
  split
  · split
    · rename_i r a u z
      obtain ⟨hu,hr,hn⟩ := ResumeProvenance.execPartial_suspended_shape _ _ _ _ _ _ _ _ z
      have lt : q < c.length := by
        apply Nat.lt_of_not_ge
        intro ge
        exact hn (hr.trans (List.drop_eq_nil_of_le ge))
      simp [hu,hr]
      omega
    · simp
    · split <;> simp
  · simp [deny]

-- Only non-publishing retries. The caller owns the current and successor slots.
structure Ask where
  owner : Bool
  g : Nat
  b : Nat
  q : Nat

def Ask.op (a : Ask) := Op.retry a.g a.b a.q

def allow (p : Policy) (s : Slot c) (f K : Nat) (v : List Value) (a : Ask) : Bool :=
  if a.owner && decide (2 ≤ K) then
    let d := act p s f a.op
    decide (d.event ≠ .deny ∧ wins d.event = 0 ∧ grants d.event = 0 ∧
      finish p d.next (f-d.fee) = .commit v)
  else false

def plan (p : Policy) (v : List Value) (s : Slot c) (f K : Nat) : List Ask → List Op
  | [] => [.resume s.g s.b]
  | a::as =>
    if allow p s f K v a then
      let d := act p s f a.op
      a.op :: plan p v d.next (f-d.fee) (K-1) as
    else plan p v s f K as

theorem scheduled (p : Policy) (v : List Value) (s : Slot c) (f K : Nat)
    (as : List Ask) (hk : 0 < K) (ok : finish p s f = .commit v) :
    ∃ es, (run p s f K (plan p v s f K as)).log = es ++ [.commit v] ∧
      (es.map wins).sum = 0 ∧ (es.map grants).sum = 0 := by
  induction as generalizing s f K with
  | nil =>
    cases K with
    | zero => omega
    | succ k => exact ⟨[],by unfold finish at ok; cases k <;> simp [plan,run,ok]⟩
  | cons a as ih =>
    rw [plan]
    split
    · rename_i ha
      simp [allow] at ha
      cases K with
      | zero => omega
      | succ k =>
        let d := act p s f a.op
        obtain ⟨es,he,hw,hg⟩ := ih d.next (f-d.fee) k (by omega) ha.2.2.2.2
        exact ⟨d.event::es,by simp [run,d] at he ⊢; exact ⟨he,⟨ha.2.2.1,hw⟩,ha.2.2.2.1,hg⟩⟩
    · exact ih s f K hk ok

def probe (p : Policy) (f K b q : Nat) (own := true) (g := 1) :=
  allow p initial f K zero ⟨own,g,b,q⟩

theorem boundaries :
    probe .refund 2 2 2 0 = false ∧ probe .refund 3 2 2 0 = true ∧
    probe .full 3 2 2 2 = true ∧ probe .full 3 1 2 2 = false ∧
    probe .full 4 2 1 3 = false ∧ probe .refund 4 2 1 3 = true ∧
    probe .refund 3 2 1 1 = false ∧ probe .refund 3 2 2 1 false = false ∧
    probe .refund 3 2 2 1 true 0 = false ∧ probe .refund 3 2 10 1 = false ∧
    allow .refund initial 3 2 [] ⟨true,1,2,1⟩ = false ∧
    (run .refund initial 5 3 (plan .refund zero initial 5 3
      [⟨true,1,1,3⟩,⟨true,1,2,2⟩])).log =
      [.trap .stackOverflow,.hold,.commit zero] := by decide

#print axioms direct
#print axioms unchanged
#print axioms retryFacts
#print axioms scheduled
#print axioms boundaries
end ReholdSettlement.Reserved

namespace ReholdSettlement.Reserved
open AxiomLang AxiomVM AxiomVM.Kernel
variable {c : List Instr}

-- The caller supplies the current slot and a checked session. No queue rewrite
-- to install a retry image is authorized here.
def imageOf (s : Slot c) (h : Held) (pid : Nat) : Process :=
  ⟨pid,h.code,[],h.stack,[],s.b⟩

def completed (st : KernelState) (ps : List Process) (pid : Nat) (v : List Value) :=
  { st with ready := ps, finished := (pid,v) :: st.finished }

theorem sessionCost (p : Policy) (s : Slot c) (h : Held) (pid f : Nat)
    (bs : BootSession) (ps : List Process) (v : List Value)
    (e : s.k = some h) (head : bs.rs.st.ready = imageOf s h pid :: ps)
    (ok : finish p s f = .commit v) :
    runBootSession h.code.length 1 f bs =
      (completed bs.rs.st ps pid v,h.code.length) ∧
    (act p s f (.resume s.g s.b)).fee = h.code.length := by
  obtain ⟨⟨peak, u, done⟩, le⟩ := (direct p s h f v e).mp ok
  have bound := execPartial_used_le s.b [] h.code.length h.code h.stack
  rw [done,Partial.used] at bound
  have cost := exec_fuel_exact _ _ _ _ _ _ _
    (execPartial_done_exec _ _ _ _ _ _ _ done)
  have eq : u = h.code.length := by omega
  subst u
  constructor
  · obtain ⟨_,z⟩ := s.origin h e
    have pos := List.length_pos_iff.mpr
      (ResumeProvenance.execPartial_suspended_shape _ _ _ _ _ _ _ _ z).2.2
    cases f with
    | zero => omega
    | succ f =>
      simp [runBootSession,runRestored,runBudget,Nat.min_eq_left le,tick,tickUsed,
        head,imageOf,done,Partial.used,completed]
  · simp only [act]
    split
    · grind
    · rename_i k ek
      have : k = h := Option.some.inj (ek.symm.trans e)
      subst k
      split
      · split <;> grind
      · grind

-- Compare two ways of returning the checked one-tick result.
def handoff (reuse : Bool) (p : Policy) (s : Slot c) (bs : BootSession)
    (owner : Bool) (g b pid f K : Nat) (v : List Value) : Option (KernelState × Nat) :=
  if owner && decide (g = s.g ∧ b = s.b ∧ 0 < K) then
    match s.k, bs.rs.st.ready with
    | some h, x :: ps =>
      if x = imageOf s h pid ∧ finish p s f = .commit v then
        some (if reuse then (completed bs.rs.st ps pid v,h.code.length)
              else runBootSession h.code.length 1 f bs)
      else none
    | _, _ => none
  else none

theorem identical (p : Policy) (s : Slot c) (bs : BootSession)
    (owner : Bool) (g b pid f K : Nat) (v : List Value) :
    handoff true p s bs owner g b pid f K v =
    handoff false p s bs owner g b pid f K v := by
  unfold handoff
  split
  · split
    · rename_i h x ps e head
      split
      · rename_i ok
        rw [ok.1] at head
        simp [(sessionCost p s h pid f bs ps v e head ok.2).1]
      · rfl
    · rfl
  · rfl

theorem afterRetry (p : Policy) (s : Slot c) (h : Held) (pid f K fee : Nat)
    (bs : BootSession) (ps : List Process) (v : List Value)
    (e : s.k = some h) (head : bs.rs.st.ready = imageOf s h pid :: ps)
    (ok : finish p s f = .commit v) :
    handoff true p s bs true s.g s.b pid (f-fee) (K-1) v =
      some (completed bs.rs.st ps pid v,h.code.length) ↔
      2 ≤ K ∧ fee + h.code.length ≤ f := by
  rw [← unchanged p s h f K fee v e ok]
  simp [handoff,e,head]

#print axioms sessionCost
#print axioms identical
#print axioms afterRetry
end ReholdSettlement.Reserved

namespace ReholdSettlement.Reserved
open AxiomLang AxiomVM AxiomVM.Kernel

def checkedSuffix : Option BootSession := do
  let bs ← sessionBootRaw (.add (.litInt 0) (.litInt 0))
  bootSession (runBootSession 1 1 3 bs).1

def casesAtEntry : Option (List Bool) := do
  let bs ← checkedSuffix
  let d := act .refund initial 3 (.retry 1 2 2)
  let check := fun (s : Slot code) g b pid f K =>
    (handoff true .refund s bs true g b pid f K zero).isSome
  let some (out,u) := handoff true .refund initial bs true 1 9 1 2 1 zero | none
  let closed ← bootSession out
  return [decide (out.finished = [(1,zero)] ∧ u = 2),check initial 1 9 1 2 1,
    (handoff true .refund initial closed true 1 9 1 2 1 zero).isSome,
    check initial 0 9 1 2 1,check initial 1 9 2 2 1,check initial 1 9 1 1 1,
    check initial 1 9 1 2 0,allow .refund initial 3 2 zero ⟨true,1,2,2⟩,
    check d.next 2 2 1 1 1]

theorem entryBoundary :
    casesAtEntry = some [true,true,false,false,false,false,false,true,false] := by
  decide

#print axioms entryBoundary
end ReholdSettlement.Reserved

namespace ReholdSettlement.Reserved
open AxiomLang AxiomVM AxiomVM.Kernel
variable {c : List Instr} {p : Policy} {v : List Value} {pid : Nat}

-- One authoritative sequential state. Owner authentication is external.
structure Ticket (c : List Instr) (p : Policy) (v : List Value) (pid : Nat) where
  s : Slot c
  bs : BootSession
  f : Nat
  K : Nat
  h : Held
  ps : List Process
  held : s.k = some h
  head : bs.rs.st.ready = imageOf s h pid :: ps
  left : 0 < K
  done : finish p s f = .commit v

def bindHead (p : Policy) (v : List Value) (pid : Nat) (s : Slot c)
    (bs : BootSession) (f K : Nat) : Option (Ticket c p v pid) :=
  match e : s.k, r : bs.rs.st.ready with
  | some h, x :: ps =>
    if ok : x = imageOf s h pid ∧ 0 < K ∧ finish p s f = .commit v then
      some ⟨s,bs,f,K,h,ps,e,by rw [r,ok.1],ok.2.1,ok.2.2⟩
    else none
  | _, _ => none

def replaceHead (t : Ticket c p v pid) (s : Slot c) (h : Held) : KernelState :=
  { t.bs.rs.st with ready := imageOf s h pid :: t.ps }

-- None means no transaction. A charged trap/drop returns some with the old image.
def stage (t : Ticket c p v pid) (a : Ask) : Option (Ticket c p v pid) :=
  if allow p t.s t.f t.K v a then
    let d := act p t.s t.f a.op
    d.next.k.bind fun h =>
      (if d.event = .hold then bootSession (replaceHead t d.next h) else some t.bs).bind
        fun bs => bindHead p v pid d.next bs (t.f-d.fee) (t.K-1)
  else none

theorem installed (t u : Ticket c p v pid) (a : Ask) (ok : stage t a = some u) :
    let d := act p t.s t.f a.op
    allow p t.s t.f t.K v a = true ∧ u.s = d.next ∧
    u.f + d.fee = t.f ∧ u.K + 1 = t.K ∧
    (d.event = .hold → u.bs.rs.st = replaceHead t d.next u.h) ∧
    (d.event ≠ .hold → u.bs = t.bs) := by
  let d := act p t.s t.f a.op
  have cost := d.ok.2.1
  have left := t.left
  unfold stage at ok
  split at ok
  case isFalse => contradiction
  rename_i pass
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨h,e,bs,b,r⟩ := ok
  simp only [bindHead] at r
  split at r
  · rename_i k x ps ek _
    have eq := Option.some.inj (ek.symm.trans e)
    subst k
    split at r
    · cases r
      refine ⟨pass,rfl,Nat.sub_add_cancel cost,Nat.sub_add_cancel left,?_,?_⟩
      · intro hold
        rw [ite_eq_left hold] at b
        unfold bootSession at b
        split at b <;> cases b
        rfl
      · intro other
        rw [ite_eq_right other] at b
        exact (Option.some.inj b).symm
    · contradiction
  · contradiction

def retryAll (t : Ticket c p v pid) (as : List Ask) : Ticket c p v pid :=
  as.foldl (fun x a => (stage x a).getD x) t

inductive Account (c : List Instr) (p : Policy) (v : List Value) (pid : Nat)
  | pending (t : Ticket c p v pid)
  | spent (st : KernelState) (s : Slot c) (f K : Nat)

def redeem (x : Account c p v pid) (owner : Bool) (g b : Nat) : Account c p v pid :=
  match x with
  | .pending t =>
    if owner && decide (g = t.s.g ∧ b = t.s.b) then
      let (st,u) := runBootSession t.h.code.length 1 t.f t.bs
      .spent st (shut t.s t.s.b) (t.f-u) (t.K-1)
    else x
  | .spent .. => x

theorem settle (t : Ticket c p v pid) :
    redeem (.pending t) true t.s.g t.s.b =
      .spent (completed t.bs.rs.st t.ps pid v) (shut t.s t.s.b)
        (t.f-t.h.code.length) (t.K-1) ∧
    t.h.code.length ≤ t.f ∧ (shut t.s t.s.b).k = none := by
  have out := sessionCost p t.s t.h pid t.f t.bs t.ps v t.held t.head t.done
  exact ⟨by simp [redeem,out.1], ((direct p t.s t.h t.f v t.held).mp t.done).2,rfl⟩

theorem consumed (t : Ticket c p v pid) (as : List Ask) (owner : Bool) (g b : Nat) :
    let u := retryAll t as
    let y := redeem (.pending u) true u.s.g u.s.b
    redeem y owner g b = y := by
  dsimp only
  rw [(settle _).1]
  rfl

theorem preserved (t u : Ticket c p v pid) (a : Ask) (ok : stage t a = some u)
    (fail : (∃ z, (act p t.s t.f a.op).event = .trap z) ∨
            (∃ w, (act p t.s t.f a.op).event = .drop w)) :
    u.s = t.s ∧ u.bs = t.bs := by
  obtain ⟨_,next,_,_,_,same⟩ := installed t u a ok
  exact ⟨next.trans ((retryFacts p t.s t.f a.g a.b a.q).2 fail),same (by grind)⟩

def sample (p : Policy) (f K : Nat) (as : List Ask) := do
  let bs ← checkedSuffix
  let t ← bindHead p zero 1 initial bs f K
  let u := retryAll t as
  let y := redeem (.pending u) true u.s.g u.s.b
  let .spent st s fuel slots := redeem y true u.s.g u.s.b | none
  return (u.s.g,u.s.b,u.f,u.K,u.h.code.length,st.finished,s.g,fuel,slots)

theorem sequenceBoundary :
    let hold : Ask := ⟨true,1,2,2⟩
    let trap : Ask := ⟨true,1,1,3⟩
    let old := some (1,9,2,2,2,[(1,zero)],2,0,1)
    sample .refund 2 2 [⟨true,1,2,0⟩] = old ∧
    sample .refund 2 2 [hold] = old ∧
    sample .refund 3 1 [hold] = some (1,9,3,1,2,[(1,zero)],2,1,0) ∧
    sample .full 4 2 [trap] = some (1,9,4,2,2,[(1,zero)],2,2,1) ∧
    sample .refund 4 2 [trap] = some (1,9,2,1,2,[(1,zero)],2,0,0) ∧
    sample .refund 5 2 [⟨true,1,2,3⟩] = some (1,9,2,1,2,[(1,zero)],2,0,0) ∧
    sample .refund 5 3 [hold,hold,⟨true,2,2,1⟩] =
      some (3,2,2,1,2,[(1,zero)],4,0,0) := by
  dsimp only
  repeat' first | apply And.intro | rfl

theorem refused (t : Ticket c p v pid) (owner : Bool) (g b : Nat)
    (bad : owner = false ∨ g ≠ t.s.g ∨ b ≠ t.s.b) :
    redeem (.pending t) owner g b = .pending t := by
  simp only [redeem]
  split <;> grind

#print axioms refused
#print axioms installed
#print axioms preserved
#print axioms settle
#print axioms consumed
#print axioms sequenceBoundary
end ReholdSettlement.Reserved

namespace ReholdSettlement.Reserved
open AxiomLang AxiomVM AxiomVM.Kernel
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- Both calls start with the same pre-state. No external grant between them.
def forkTrace (q : Nat) := do
  let bs ← checkedSuffix
  let old ← bindHead .refund zero 1 initial bs 3 2
  let newer ← stage old ⟨true,1,2,q⟩
  let .spent a _ fa ka := redeem (.pending newer) true newer.s.g newer.s.b | none
  let .spent b _ fb kb := redeem (.pending old) true old.s.g old.s.b | none
  return ((old.f,old.K,old.h.code.length),(newer.f,newer.K,newer.h.code.length),
    (a.finished,fa,ka),(b.finished,fb,kb),(old.f-fa)+(old.f-fb))

theorem forkCost :
    forkTrace 2 = some ((3,2,2),(1,1,1),([(1,zero)],0,0),([(1,zero)],1,1),5) ∧
    forkTrace 0 = some ((3,2,2),(3,1,3),([(1,zero)],0,0),([(1,zero)],1,1),5) := by
  constructor <;> rfl

-- Even a charged failure can leave the generation and cap unchanged.
def sameStamp := do
  let bs ← checkedSuffix
  let old ← bindHead .refund zero 1 initial bs 4 2
  let newer ← stage old ⟨true,1,1,3⟩
  return ((old.s.g,old.s.b,old.f,old.K),(newer.s.g,newer.s.b,newer.f,newer.K))

theorem staleBalance : sameStamp = some ((1,9,4,2),(1,9,2,1)) := rfl

#print axioms forkCost
#print axioms staleBalance
#eval forkTrace 2
#eval forkTrace 0
#eval sameStamp
end ReholdSettlement.Reserved

namespace ReholdSettlement.Reserved
open AxiomLang AxiomVM AxiomVM.Kernel

-- Smallest positive work case. A zero slice restores the identical image.
def oneInstructionFork := do
  let old ← sessionBootRaw (.litInt 0)
  let (st,u) := runBootSession 0 1 1 old
  let copy ← bootSession st
  let (a,i) := runBootSession 1 1 (1-u) copy
  let (b,j) := runBootSession 1 1 1 old
  return (u,a.finished,b.finished,i+j)

theorem duplicateOne :
    oneInstructionFork = some (0,[(1,zero)],[(1,zero)],2) := rfl

#print axioms duplicateOne
#eval oneInstructionFork
end ReholdSettlement.Reserved
