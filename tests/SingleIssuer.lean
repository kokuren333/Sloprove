import AxiomVM.SessionEntry
import AxiomProofs.KernelSlices

namespace AxiomVM.Kernel.SingleIssuer
open AxiomLang
set_option maxHeartbeats 1200000

structure Frame (v : List Value) where
  bs : BootSession
  p : Process
  head : bs.rs.st.ready = [p]
  pos : 0 < p.code.length
  ok : execPartial p.maxStack p.env p.code.length p.code p.stack = .done v p.code.length

variable {v : List Value}
def cost (x : Frame v) := x.p.code.length

theorem splitRun (x : Frame v) (q : Nat) (h : q < cost x) :
    ∃ c s, execPartial x.p.maxStack x.p.env q x.p.code x.p.stack = .suspended c s q ∧
      c.length + q = cost x ∧
      execPartial x.p.maxStack x.p.env c.length c s = .done v c.length := by
  unfold cost at *
  have a := execPartial_add x.p.maxStack x.p.env q (x.p.code.length-q) x.p.code x.p.stack
  rw [Nat.add_sub_of_le (by omega), x.ok] at a
  have b := execPartial_used_le x.p.maxStack x.p.env q x.p.code x.p.stack
  cases e : execPartial x.p.maxStack x.p.env q x.p.code x.p.stack with
  | done t u => simp [e,Partial.resumeWith] at a; simp [e,Partial.used] at b; omega
  | trapped => simp [e,Partial.resumeWith] at a
  | suspended c s u =>
    simp only [e,Partial.used] at b
    simp only [e,Partial.resumeWith] at a
    obtain ⟨pre,m,n⟩ := execPartial_suspended_suffix _ _ _ _ _ _ _ _ e
    have l := congrArg List.length m
    rw [List.length_append,n] at l
    have d := execPartial_used_le x.p.maxStack x.p.env (x.p.code.length-q) c s
    cases z : execPartial x.p.maxStack x.p.env (x.p.code.length-q) c s <;>
      simp [z,Partial.addUsed] at a
    simp only [z,Partial.used] at d
    obtain ⟨rfl,rfl'⟩ := a
    have uq : u = q := by omega
    rw [uq] at l rfl' ⊢
    refine ⟨c,s,rfl,by omega,?_⟩
    rw [show x.p.code.length-q = c.length by omega] at z
    exact z.trans (by congr 1; omega)

def after (x : Frame v) (q : Nat) : BootSession :=
  ⟨⟨bootCfg,(runBootSession q 1 (cost x) x.bs).1,runBootSession_restored⟩,rfl⟩

def front (x : Frame v) (q : Nat) := ((after x q).rs.st.ready.headD x.p)

theorem slice (x : Frame v) (q : Nat) (h : q < cost x) :
    let p := front x q
    (after x q).rs.st.ready = [p] ∧ p.code.length + q = cost x ∧
    execPartial p.maxStack p.env p.code.length p.code p.stack = .done v p.code.length ∧
    (runBootSession q 1 (cost x) x.bs).2 = q ∧ p.maxStack = x.p.maxStack := by
  obtain ⟨c,s,e,m,n⟩ := splitRun x q h
  cases k : cost x with
  | zero => omega
  | succ i =>
    have j : min q (i+1) = q := Nat.min_eq_left (by omega)
    simp [front,after,runBootSession,runRestored,k,runBudget,j,tick,tickUsed,x.head,e,
      Partial.used,n,show c.length + q = i+1 by omega]

def hold (x : Frame v) (q : Nat) (h : q < cost x) : Frame v :=
  let a := slice x q h
  ⟨after x q,front x q,a.1,by have := a.2.1; omega,a.2.2.1⟩

def finish (x : Frame v) := runBootSession (cost x) 1 (cost x) x.bs

theorem completes (x : Frame v) :
    (finish x).1.ready = [] ∧ (finish x).1.finished = (x.p.pid,v)::x.bs.rs.st.finished ∧
    (finish x).2 = cost x := by
  have pos := x.pos
  have e := x.ok
  unfold finish cost
  cases k : x.p.code.length with
  | zero => omega
  | succ i =>
    rw [k] at e
    simp [runBootSession,runRestored,runBudget,tick,tickUsed,x.head,e,Partial.used]

-- A successful check spends n. A failed check spends the actual prefix,
-- including a failing instruction. No diagnostic result is published.
structure Audit (v : List Value) (n b : Nat) where
  used : Nat
  bound : used ≤ n
  result : Option { x : Frame v // cost x = n ∧ x.p.maxStack = b }

def inspectRun (v : List Value) (n b : Nat) (bs : BootSession) : Audit v n b :=
  match r : bs.rs.st.ready with
  | [p] =>
    if h : p.code.length = n ∧ p.maxStack = b ∧ 0 < p.code.length then
      let a := execPartial_used_le p.maxStack p.env p.code.length p.code p.stack
      match e : execPartial p.maxStack p.env p.code.length p.code p.stack with
      | .done t u =>
        if ok : t = v ∧ u = p.code.length then
          ⟨n,(Nat.le_refl _),some ⟨⟨bs,p,r,h.2.2,by rw [e,ok.1,ok.2]⟩,h.1,h.2.1⟩⟩
        else ⟨u,by rw [e] at a; rw [← h.1]; exact a,none⟩
      | .trapped _ u | .suspended _ _ u =>
        ⟨u,by rw [e] at a; rw [← h.1]; exact a,none⟩
    else ⟨0,Nat.zero_le _,none⟩
  | _ => ⟨0,Nat.zero_le _,none⟩

structure Bank (v : List Value) where
  root : Frame v
  cur : Frame v
  fuel : Nat
  extra : Nat
  rev : Nat
  funded : cost cur ≤ fuel
  short : cost cur ≤ cost root
  cap : cur.p.maxStack = root.p.maxStack

-- The owner allocates an implicit final call in addition to extra.
def start (raw : Raw) (v : List Value) (fuel extra : Nat) : Nat × Option (Bank v) :=
  match sessionBootRaw raw with
  | none => (0,none)
  | some bs =>
    let n := bs.rs.st.maxCode
    if ok : n+n ≤ fuel then
      let a := inspectRun v n 9 bs
      (a.used,a.result.map fun x =>
        ⟨x.val,x.val,fuel-a.used,extra,0,by
          have := a.bound
          rw [x.property.1]; omega,(Nat.le_refl _),rfl⟩)
    else (0,none)

def lower (x : Frame v) (b : Nat) : Audit v (cost x) b :=
  let st := { x.bs.rs.st with ready := [{ x.p with maxStack := b }] }
  match bootSession st with
  | none => ⟨0,Nat.zero_le _,none⟩
  | some bs => inspectRun v (cost x) b bs

inductive Event where
  | deny | failed | held | done (value : List Value)
  deriving DecidableEq, Repr

structure Change (s : Bank v) where
  next : Bank v
  audit : Nat
  work : Nat
  event : Event
  ledger : next.fuel + audit + work = s.fuel
  stamp : next.rev = s.rev + 1
  count : next.extra + 1 = s.extra
  shrink : next.root.p.maxStack ≤ s.root.p.maxStack
  noCommit : event = .held ∨ event = .failed
  saved : event = .failed → next.cur = s.cur ∧ next.root = s.root ∧ work = 0

def install (s : Bank v) (x : Frame v) (fee q : Nat)
    (room : 0 < s.extra) (fits : cost x + fee ≤ s.fuel)
    (narrow : x.p.maxStack ≤ s.root.p.maxStack) (lt : q < cost x) : Change s :=
  let a := slice x q lt
  have m : cost (hold x q lt) + q = cost x := a.2.1
  ⟨⟨x,hold x q lt,s.fuel-fee-q,s.extra-1,s.rev+1,by omega,by omega,a.2.2.2.2⟩,
    fee,q,.held,by dsimp; omega,rfl,Nat.sub_add_cancel room,narrow,.inl rfl,by simp⟩

def retry (s : Bank v) (rev b q : Nat) : Option (Change s) :=
  if h : rev = s.rev ∧ 0 < s.extra ∧ b ≤ s.root.p.maxStack ∧
      q < cost s.root ∧ cost s.root ≤ s.fuel then
    if b = s.root.p.maxStack then
      some (install s s.root 0 q h.2.1 h.2.2.2.2 (Nat.le_refl _) h.2.2.2.1)
    else if pre : cost s.root + cost s.root ≤ s.fuel then
      let a := lower s.root b
      have bd := a.bound
      match a.result with
      | none =>
        have sh := s.short
        some ⟨⟨s.root,s.cur,s.fuel-a.used,s.extra-1,s.rev+1,by omega,sh,s.cap⟩,
          a.used,0,.failed,by dsimp; omega,rfl,Nat.sub_add_cancel h.2.1,
          (Nat.le_refl _),.inr rfl,by simp⟩
      | some x =>
        some (install s x.val a.used q h.2.1 (by rw [x.property.1]; omega)
          (by rw [x.property.2]; exact h.2.2.1) (by rw [x.property.1]; exact h.2.2.2.1))
    else none
  else none

theorem exactReserve (x : Frame v) (q f : Nat) (lt : q < cost x) :
    q ≤ f ∧ cost (hold x q lt) ≤ f-q ↔ cost x ≤ f := by
  have m : cost (hold x q lt) + q = cost x := (slice x q lt).2.1
  omega

theorem admission (raw : Raw) (v : List Value) (f k u : Nat) (s : Bank v)
    (ok : start raw v f k = (u,some s)) :
    (sessionBootRaw raw).isSome ∧ s.fuel + u = f ∧ s.extra = k ∧
    s.rev = 0 ∧ s.cur = s.root ∧ s.root.p.maxStack = 9 := by
  unfold start at ok
  split at ok
  · simp at ok
  rename_i bs e
  dsimp only at ok
  split at ok
  · rename_i pre
    have b := (inspectRun v bs.rs.st.maxCode 9 bs).bound
    cases a : (inspectRun v bs.rs.st.maxCode 9 bs).result with
    | none => simp [a] at ok
    | some x =>
      simp only [a,Option.map_some,Prod.mk.injEq,Option.some.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨by simp [e],Nat.sub_add_cancel (by omega),rfl,rfl,rfl,x.property.2⟩
  · simp at ok

inductive Request where
  | rehold (rev cap q : Nat)
  | resume (rev : Nat)
  deriving Repr

structure Receipt where
  event : Event
  audit : Nat := 0
  work : Nat := 0
  deriving Repr, DecidableEq

def dispatch (state : Option (Bank v)) (r : Request) : Option (Bank v) × Receipt :=
  match state with
  | none => (none,{event := .deny})
  | some s =>
    match r with
    | .rehold g b q =>
      match retry s g b q with
      | none => (some s,{event := .deny})
      | some a => (some a.next,⟨a.event,a.audit,a.work⟩)
    | .resume g =>
      if g = s.rev then
        let (st,u) := finish s.cur
        (none,⟨.done (st.finished.headD (0,[])).2,0,u⟩)
      else (some s,{event := .deny})

theorem stale (s : Bank v) (g b q : Nat) (bad : g ≠ s.rev) :
    dispatch (some s) (.rehold g b q) = (some s,{event := .deny}) ∧
    dispatch (some s) (.resume g) = (some s,{event := .deny}) := by
  simp [dispatch,retry,bad]

theorem finalCall (s : Bank v) :
    dispatch (some s) (.resume s.rev) = (none,⟨.done v,0,cost s.cur⟩) ∧
    cost s.cur ≤ s.fuel := by
  have a := completes s.cur
  exact ⟨by simp [dispatch,a.2.1,a.2.2],s.funded⟩

-- One fixed authorization. Only the latest cell may be supplied to step.
-- The pure receiver and accounting above reproduce the reserved-session prototype.
theorem startBound (raw : Raw) (v : List Value) (f k : Nat) :
    (start raw v f k).1 ≤ f ∧ ((start raw v f k).2.isSome → 2 ≤ f) := by
  unfold start
  split
  · simp
  rename_i bs _
  dsimp only
  split
  · rename_i pre
    have bd := (inspectRun v bs.rs.st.maxCode 9 bs).bound
    constructor
    · dsimp; omega
    cases e : (inspectRun v bs.rs.st.maxCode 9 bs).result with
    | none => simp
    | some x =>
      have pos : 0 < cost x.val := x.val.pos
      rw [x.property.1] at pos
      intro; omega
  · simp

inductive Cell (v : List Value) where
  | fresh (fuel : Nat)
  | failed (left : Nat)
  | active (s : Bank v)
  | sealed (result : List Value) (left : Nat)

inductive Cmd where
  | issue
  | call (r : Request)
  | restart  -- read latest committed state only

def left : Cell v → Nat
  | .fresh f | .failed f | .sealed _ f => f
  | .active s => s.fuel

def issued : Cell v → Nat
  | .active _ | .sealed .. => 1
  | _ => 0

def record : Cell v → List (List Value)
  | .sealed t _ => [t]
  | _ => []

def emitted : Event → List (List Value)
  | .done t => [t]
  | _ => []

structure Out (v : List Value) where
  cell : Cell v
  audit : Nat := 0
  work : Nat := 0
  grants : Nat := 0
  commits : List (List Value) := []

def step (raw : Raw) (k : Nat) (c : Cell v) (cmd : Cmd) : Out v :=
  match c, cmd with
  | .fresh f, .issue =>
    let (u,b) := start raw v f k
    match b with
    | none => {cell := .failed (f-u), audit := u}
    | some s => {cell := .active s, audit := u, grants := 1}
  | .active s, .call r =>
    let (b,o) := dispatch (some s) r
    let next := match b,o.event with
      | some t,_ => Cell.active t
      | none,.done x => .sealed x (s.fuel-o.work)
      | none,_ => .failed (s.fuel-o.audit-o.work)
    ⟨next,o.audit,o.work,0,emitted o.event⟩
  | _,_ => {cell := c}

def Laws (c : Cell v) (o : Out v) : Prop :=
  left o.cell + o.audit + o.work = left c ∧
  issued o.cell = issued c + o.grants ∧
  record o.cell = record c ++ o.commits ∧
  (∀ t ∈ o.commits, t = v)

theorem one (raw : Raw) (k : Nat) (c : Cell v) (cmd : Cmd) :
    Laws c (step raw k c cmd) := by
  cases c <;> cases cmd <;> try simp [step,Laws]
  · rename_i f
    cases e : start raw v f k with
    | mk u b =>
      cases b with
      | none =>
        have h := (startBound raw v f k).1
        rw [e] at h
        simp [left,issued,record,Nat.sub_add_cancel (show u ≤ f from h)]
      | some s =>
        have h := (admission raw v f k u s e).2.1
        simp [left,issued,record,h]
  · rename_i s r
    cases r with
    | resume g =>
      by_cases h : g = s.rev
      · subst g
        simp [(finalCall s).1,left,record,issued,emitted,Nat.sub_add_cancel s.funded]
      · simp [dispatch,h,left,record,issued,emitted]
    | rehold g b q =>
      cases e : retry s g b q with
      | none => simp [dispatch,e,left,record,issued,emitted]
      | some a =>
        rcases a.noCommit with h|h <;>
          simp [dispatch,e,h,left,record,issued,emitted,a.ledger]

def run (raw : Raw) (k : Nat) (c : Cell v) : List Cmd → Out v
  | [] => {cell := c}
  | r::rs =>
    let a := step raw k c r
    let b := run raw k a.cell rs
    ⟨b.cell,a.audit+b.audit,a.work+b.work,a.grants+b.grants,a.commits++b.commits⟩

theorem many (raw : Raw) (k : Nat) (c : Cell v) (rs : List Cmd) :
    Laws c (run raw k c rs) := by
  induction rs generalizing c with
  | nil => simp [run,Laws]
  | cons r rs ih =>
    obtain ⟨a,b,d,e⟩ := one raw k c r
    obtain ⟨f,g,h,i⟩ := ih (step raw k c r).cell
    simp only [Laws,run]
    refine ⟨by omega,by omega,by rw [h,d,List.append_assoc],?_⟩
    intro t ht
    rcases List.mem_append.mp ht with m|m
    · exact e t m
    · exact i t m

theorem safety (raw : Raw) (v : List Value) (f k : Nat) (rs : List Cmd) :
    let o := run raw k (.fresh (v:=v) f) rs
    left o.cell + o.audit + o.work = f ∧ o.grants ≤ 1 ∧
    o.commits.length ≤ o.grants ∧ record o.cell = o.commits ∧
    (∀ t ∈ o.commits, t = v) := by
  obtain ⟨a,b,d,e⟩ := many raw k (.fresh (v:=v) f) rs
  rw [show issued (Cell.fresh (v:=v) f) = 0 by rfl,Nat.zero_add] at b
  rw [show record (Cell.fresh (v:=v) f) = [] by rfl,List.nil_append] at d
  have bound (c : Cell v) : issued c ≤ 1 ∧ (record c).length ≤ issued c := by
    cases c <;> simp [issued,record]
  have h := bound (run raw k (.fresh (v:=v) f) rs).cell
  rw [b,d] at h
  exact ⟨a,h.1,h.2,d,e⟩

-- A trusted final slot, separate from the rehold allowance.
def drain : Cell v → List Cmd
  | .active s => [.call (.resume s.rev)]
  | _ => []

theorem scheduled (raw : Raw) (v : List Value) (f k : Nat) (rs : List Cmd)
    (ok : (run raw k (.fresh (v:=v) f) rs).grants = 1) :
    let a := run raw k (.fresh (v:=v) f) rs
    let b := run raw k a.cell (drain a.cell)
    a.commits ++ b.commits = [v] ∧
    b.cell = .sealed v (left b.cell) ∧
    left b.cell + a.audit + a.work + b.audit + b.work = f := by
  obtain ⟨h,g,r,t⟩ := many raw k (.fresh (v:=v) f) rs
  generalize run raw k (.fresh (v:=v) f) rs = a at *
  rw [ok] at g
  cases e : a.cell with
  | fresh | failed => simp [e,issued] at g
  | sealed x rem =>
    simp [e,record] at r
    have eq := t x (by rw [← r]; simp)
    subst x
    simp [e,run,drain,← r,left]
    simpa [e,left] using h
  | active s =>
    simp [e,record] at r
    simp [e,left] at h
    simp [e,drain,run,step,(finalCall s).1,emitted,r,left]
    have := s.funded
    omega

theorem admitted (raw : Raw) (v : List Value) (f k u : Nat) (s : Bank v)
    (ok : start raw v f k = (u,some s)) (rs : List Cmd) :
    (run raw k (.fresh (v:=v) f) (.issue::rs)).grants = 1 := by
  have h := (safety raw v f k (.issue::rs)).2.1
  simp [run,step,ok] at h ⊢
  omega

-- A fork loses the induction hypothesis even when the revision is genuine.
theorem rollback (raw : Raw) (k : Nat) (s : Bank v) :
    let c := Cell.active s
    let r := Cmd.call (.resume s.rev)
    let a := step raw k c r
    let replay := step raw k c r
    let latest := step raw k a.cell r
    a.commits ++ replay.commits = [v,v] ∧
    latest.commits = [] ∧ latest.cell = a.cell ∧
    left replay.cell + a.work + replay.work > left c := by
  simp [step,(finalCall s).1,emitted,left]
  have h : 0 < cost s.cur := s.cur.pos
  omega

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def observe (raw : Raw) (v : List Value) (f k : Nat) (rs : List Cmd) :=
  let o := run raw k (.fresh (v:=v) f) rs
  (o.grants,o.audit,o.work,left o.cell,o.commits,record o.cell)

def tiny := Raw.litInt 0
def zeroStack := [Value.int 0]
def finish0 := Cmd.call (.resume 0)
def test (rs : List Cmd) := observe tiny zeroStack 2 0 rs

example : test [.issue,.issue,.restart,finish0,.restart,.issue,finish0] =
    (1,1,1,0,[zeroStack],[zeroStack]) := by rfl
example : test [.issue,.issue,.restart] = (1,1,0,1,[],[]) := by rfl
example : observe tiny zeroStack 1 0 [.issue,finish0] = (0,0,0,1,[],[]) := by rfl
example : observe tiny [] 2 0 [.issue,.restart,.issue,finish0] = (0,1,0,1,[],[]) := by rfl
example : observe (.litBool true) zeroStack 2 0 [.issue] = (0,0,0,2,[],[]) := by rfl
example : observe (.litInt 20) zeroStack 2 0 [.issue] = (0,0,0,2,[],[]) := by rfl

def mixed := observe (.add (.litInt 0) (.litInt 3)) [.int 3] 10 2
  [.issue,.call (.rehold 0 9 1),.issue,.call (.rehold 1 1 2),.restart,
   .call (.resume 1),.call (.resume 2),.issue,.call (.resume 2)]
example : mixed = (1,5,3,2,[[.int 3]],[[.int 3]]) := by rfl

def restored (old : Bool) :=
  let c := (step tiny 0 (.fresh (v:=zeroStack) 2) .issue).cell
  let a := step tiny 0 c finish0
  let b := step tiny 0 (if old then c else a.cell) finish0
  (a.work+b.work,left b.cell,a.commits++b.commits,record b.cell)

example : restored false = (1,0,[zeroStack],[zeroStack]) := by rfl
example : restored true = (2,0,[zeroStack,zeroStack],[zeroStack]) := by rfl
#eval test [.issue,.issue,.restart,finish0,.restart,.issue,finish0]
#eval mixed
#eval restored false
#eval restored true
#print axioms startBound
#print axioms safety
#print axioms admitted
#print axioms scheduled
#print axioms rollback
end AxiomVM.Kernel.SingleIssuer

namespace AxiomVM.Kernel.SingleIssuer
open AxiomLang
variable {v : List Value}

-- Split the request stream at any boundary. Only the current cell crosses it.
theorem checkpoint (raw : Raw) (k f : Nat) (xs ys : List Cmd) :
    let a := run raw k (.fresh (v:=v) f) xs
    let b := run raw k a.cell ys
    let os := a.commits ++ b.commits
    left b.cell + (a.audit + b.audit) + (a.work + b.work) = f ∧
    record b.cell = os ∧ os.length ≤ a.grants + b.grants ∧
    a.grants + b.grants ≤ 1 ∧
    (a.grants + b.grants = 1 →
      let z := run raw k b.cell (drain b.cell)
      os ++ z.commits = [v] ∧ z.cell = .sealed v (left z.cell) ∧
      left z.cell + a.audit + b.audit + z.audit + a.work + b.work + z.work = f) := by
  dsimp only
  obtain ⟨h,g,r,t⟩ := many raw k (.fresh (v:=v) f) xs
  generalize run raw k (.fresh (v:=v) f) xs = a at *
  obtain ⟨i,j,l,m⟩ := many raw k a.cell ys
  generalize run raw k a.cell ys = b at *
  change left a.cell + a.audit + a.work = f at h
  change issued a.cell = 0 + a.grants at g
  rw [Nat.zero_add] at g
  change record a.cell = [] ++ a.commits at r
  rw [List.nil_append] at r
  rw [r] at l
  rw [g] at j
  have bd (c : Cell v) : (record c).length ≤ issued c ∧ issued c ≤ 1 := by
    cases c <;> simp [record,issued]
  have u := bd b.cell
  rw [l,j] at u
  refine ⟨by omega,l,u.1,u.2,?_⟩
  intro ok
  rw [ok] at j
  cases e : b.cell with
  | fresh | failed => simp [e,issued] at j
  | active s =>
    simp [e,record] at l
    rw [← i,e] at h; simp only [left] at h
    simp [drain,run,step,(finalCall s).1,emitted,l.1,l.2,left]
    have := s.funded
    omega
  | sealed x rem =>
    simp [e,record] at l
    have eq : x = v := by
      have mem : x ∈ a.commits ++ b.commits := by rw [← l]; simp
      exact (List.mem_append.mp mem).elim (t x) (m x)
    subst x
    rw [← i,e] at h; simp only [left] at h
    simp [drain,run,left,← l]
    omega

-- A failed attempt preserves the VM position, not the previous spending rights.
theorem paid (raw : Raw) (k : Nat) (s : Bank v) (g b q : Nat) (a : Change s)
    (ok : retry s g b q = some a) (fail : a.event = .failed) :
    step raw k (.active s) (.call (.rehold g b q)) =
      ⟨.active a.next,a.audit,0,0,[]⟩ ∧
    a.next.root = s.root ∧ a.next.cur = s.cur ∧
    a.next.fuel + a.audit = s.fuel ∧ a.next.extra + 1 = s.extra ∧
    step raw k (.active a.next) (.call (.resume s.rev)) = {cell := .active a.next} ∧
    step raw k (.active a.next) (.call (.resume a.next.rev)) =
      ⟨.sealed v (s.fuel-a.audit-cost s.cur),0,cost s.cur,0,[v]⟩ := by
  obtain ⟨cur,root,w⟩ := a.saved fail
  have l := a.ledger
  rw [w,Nat.add_zero] at l
  have ne : s.rev ≠ a.next.rev := by rw [a.stamp]; omega
  refine ⟨by simp [step,dispatch,ok,fail,w,emitted],root,cur,l,a.count,?_,?_⟩
  · simp [step,(stale a.next s.rev b q ne).2,emitted]
  · have h : s.fuel-a.audit = a.next.fuel := by omega
    simp [step,(finalCall a.next).1,emitted,cur,h]

-- All strict cut positions, including zero. Hold runs from the root.
theorem atCut (raw : Raw) (k : Nat) (s : Bank v) (q : Nat)
    (room : 0 < s.extra) (fits : cost s.root ≤ s.fuel) (lt : q < cost s.root) :
    ∃ t : Bank v,
      step raw k (.active s) (.call (.rehold s.rev s.root.p.maxStack q)) =
        ⟨.active t,0,q,0,[]⟩ ∧
      t.rev = s.rev+1 ∧ cost t.cur + q = cost s.root ∧
      step raw k (.active t) (.call (.resume t.rev)) =
        ⟨.sealed v (s.fuel-cost s.root),0,cost t.cur,0,[v]⟩ := by
  let a := install s s.root 0 q room fits (Nat.le_refl _) lt
  have e : retry s s.rev s.root.p.maxStack q = some a := by
    simp [retry,room,lt,fits,a]
  have len : cost a.next.cur + q = cost s.root := (slice s.root q lt).2.1
  refine ⟨a.next,?_,a.stamp,len,?_⟩
  · simp [step,dispatch,e]; exact ⟨rfl,rfl,rfl⟩
  · have sub : a.next.fuel - cost a.next.cur = s.fuel-cost s.root := by
      have l : a.next.fuel + 0 + q = s.fuel := a.ledger
      omega
    simp [step,(finalCall a.next).1,emitted,sub]

-- Changing the order changes fees even with one identical result.
def orderProbe (rs : List Cmd) := observe (.add (.litInt 0) (.litInt 3)) [.int 3] 10 2
  ([.issue,.call (.rehold 0 9 1)] ++ rs)
def badCap := Cmd.call (.rehold 1 1 2)
def endAt (n : Nat) := Cmd.call (.resume n)
example : orderProbe [badCap,badCap,endAt 1] = (1,5,1,4,[],[]) := by rfl
example : orderProbe [badCap,badCap,endAt 1,endAt 2] =
    (1,5,3,2,[[.int 3]],[[.int 3]]) := by rfl
example : orderProbe [endAt 1,badCap,endAt 2] =
    (1,3,3,4,[[.int 3]],[[.int 3]]) := by rfl
#eval orderProbe [badCap,badCap,endAt 1]
#eval orderProbe [badCap,badCap,endAt 1,endAt 2]
#eval orderProbe [endAt 1,badCap,endAt 2]
#print axioms checkpoint
#print axioms paid
#print axioms atCut

-- A rollback before the sole completion can erase fees without a duplicate output.
def feeFork (old : Bool) :=
  let raw := Raw.add (.litInt 0) (.litInt 3)
  let a := run raw 2 (.fresh (v:=[.int 3]) 10) [.issue,.call (.rehold 0 9 1)]
  let b := step raw 2 a.cell badCap
  let c := if old then a.cell else b.cell
  let z := run raw 2 c (drain c)
  (a.audit+b.audit+z.audit,a.work+b.work+z.work,left z.cell,
    a.commits++b.commits++z.commits,record z.cell)

example : feeFork false = (5,3,2,[[.int 3]],[[.int 3]]) := by rfl
example : feeFork true = (5,3,4,[[.int 3]],[[.int 3]]) := by rfl
#eval feeFork false
#eval feeFork true

theorem lostFee (raw : Raw) (k : Nat) (s : Bank v) (a : Change s)
    (fail : a.event = .failed) (positive : 0 < a.audit) :
    let x := step raw k (.active s) (.call (.resume s.rev))
    let y := step raw k (.active a.next) (.call (.resume a.next.rev))
    x.commits = y.commits ∧ record x.cell = record y.cell ∧
    left x.cell = left y.cell + a.audit ∧ left x.cell + a.audit + x.work > s.fuel := by
  obtain ⟨c,_,w⟩ := a.saved fail
  have := a.ledger
  have fund := a.next.funded
  simp [step,(finalCall s).1,(finalCall a.next).1,c,left,record]
  rw [c] at fund
  omega
#print axioms lostFee
end AxiomVM.Kernel.SingleIssuer

namespace AxiomVM.Kernel.SingleIssuer.Checkpoint
open AxiomLang
variable {v : List Value}

-- A checkpoint is local to one owner. No operation imports a Cell.
def ticket : Cell v → Option Nat
  | .fresh _ => some 0
  | .active s => some (s.rev+1)
  | _ => none

structure Packet where
  expected : Nat
  cmd : Cmd

def decode (c : Cell v) (p : Packet) : Cmd :=
  if ticket c = some p.expected then p.cmd else .restart

def applyPacket (r : Raw) (k : Nat) (c : Cell v) (p : Packet) :=
  step r k c (decode c p)

theorem reject (r : Raw) (k : Nat) (c : Cell v) (p : Packet)
    (h : ticket c ≠ some p.expected) :
    applyPacket r k c p = {cell := c} := by
  simp only [applyPacket,decode,ite_eq_right h]
  cases c <;> rfl

-- A matching number cannot denote a different snapshot later in the same history.
def Later (c d : Cell v) : Prop :=
  ∀ j, ticket d = some j → ∃ i, ticket c = some i ∧ i ≤ j ∧ (i = j → c = d)

theorem advance (r : Raw) (k : Nat) (c : Cell v) (cmd : Cmd) :
    Later c (step r k c cmd).cell := by
  have refl (x : Cell v) : Later x x := fun j h => ⟨j,h,Nat.le_refl _,fun _ => rfl⟩
  cases c with
  | fresh f =>
    cases cmd with
    | issue =>
      simp only [step]
      cases start r v f k with
      | mk u b =>
        cases b <;> simp [Later,ticket]
    | _ => apply refl
  | active s =>
    cases cmd with
    | call a =>
      cases a with
      | resume g =>
        by_cases e : g = s.rev
        · subst g; simp [step,(finalCall s).1,Later,ticket]
        · simp [step,dispatch,e]; apply refl
      | rehold g b q =>
        cases e : retry s g b q with
        | none => simp [step,dispatch,e]; apply refl
        | some a => simp [step,dispatch,e,Later,ticket,a.stamp]
    | _ => apply refl
  | _ => cases cmd <;> apply refl

theorem history (r : Raw) (k : Nat) (c : Cell v) (xs : List Cmd) :
    Later c (run r k c xs).cell := by
  induction xs generalizing c with
  | nil => exact fun j h => ⟨j,h,Nat.le_refl _,fun _ => rfl⟩
  | cons x xs ih =>
    intro j hj
    obtain ⟨m,hm,lm,em⟩ := ih (step r k c x).cell j hj
    obtain ⟨i,hi,li,ei⟩ := advance r k c x m hm
    exact ⟨i,hi,by omega,fun _ => (ei (by omega)).trans (em (by omega))⟩

theorem expired (r : Raw) (k : Nat) (c : Cell v) (xs : List Cmd) (p : Packet)
    (h : ticket c = some p.expected) (changed : c ≠ (run r k c xs).cell) :
    applyPacket r k (run r k c xs).cell p = {cell := (run r k c xs).cell} := by
  apply reject
  intro e
  obtain ⟨i,hi,_,eq⟩ := history r k c xs _ e
  exact changed (eq (Option.some.inj (hi.symm.trans h)))

def linear (r : Raw) (k : Nat) (c : Cell v) : List Packet → List Cmd
  | [] => []
  | p::ps => decode c p :: linear r k (applyPacket r k c p).cell ps

def trace (r : Raw) (k : Nat) (c : Cell v) : List Packet → Out v
  | [] => {cell := c}
  | p::ps =>
    let a := applyPacket r k c p
    let b := trace r k a.cell ps
    ⟨b.cell,a.audit+b.audit,a.work+b.work,a.grants+b.grants,a.commits++b.commits⟩

theorem refineTrace (r : Raw) (k : Nat) (c : Cell v) (ps : List Packet) :
    trace r k c ps = run r k c (linear r k c ps) := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => simp only [trace,linear,run,ih,applyPacket]

theorem boundary (r : Raw) (k f : Nat) (ps : List Packet) :
    let a := trace r k (.fresh (v:=v) f) ps
    left a.cell + a.audit + a.work = f ∧ a.grants ≤ 1 ∧
    a.commits.length ≤ a.grants ∧ record a.cell = a.commits ∧
    (a.grants = 1 →
      let b := run r k a.cell (drain a.cell)
      a.commits ++ b.commits = [v] ∧ b.cell = .sealed v (left b.cell) ∧
      left b.cell + a.audit + a.work + b.audit + b.work = f) := by
  rw [refineTrace]
  obtain ⟨a,b,c,d,_⟩ := safety r v f k (linear r k (.fresh (v:=v) f) ps)
  exact ⟨a,b,c,d,scheduled r v f k _⟩

theorem afterFailure (r : Raw) (k : Nat) (s : Bank v) (b q : Nat) (a : Change s)
    (ok : retry s s.rev b q = some a) (fail : a.event = .failed) :
    applyPacket r k (.active s) ⟨s.rev+1,.call (.rehold s.rev b q)⟩ =
      ⟨.active a.next,a.audit,0,0,[]⟩ ∧
    a.next.cur = s.cur ∧ a.next.root = s.root ∧
    a.next.fuel + a.audit = s.fuel ∧ a.next.extra + 1 = s.extra ∧
    (∀ x, applyPacket r k (.active a.next) ⟨s.rev+1,x⟩ = {cell := .active a.next}) ∧
    applyPacket r k (.active a.next) ⟨a.next.rev+1,.call (.resume a.next.rev)⟩ =
      ⟨.sealed v (a.next.fuel-cost s.cur),0,cost s.cur,0,[v]⟩ := by
  obtain ⟨first,root,cur,l,count,_,last⟩ := paid r k s _ _ _ a ok fail
  refine ⟨?_,cur,root,l,count,fun x => reject _ _ _ _ (by simp [ticket,a.stamp]),?_⟩
  · simpa only [applyPacket,decode,ticket,ite_true] using first
  · have e : s.fuel-a.audit = a.next.fuel := by omega
    rw [e] at last
    simpa only [applyPacket,decode,ticket,ite_true] using last

-- Even with arbitrary local metadata, a full reset before the second
-- request replays its output. The observer's log survives outside the reset.
theorem indistinguishable {σ α β : Type} (localStep : σ → α → σ × List β)
    (before restoredState : σ) (same : restoredState = before) (request : α)
    (value : β) (live : (localStep before request).2 = [value]) :
    (localStep restoredState request) = (localStep before request) ∧
    (localStep before request).2 ++ (localStep restoredState request).2 = [value,value] := by
  rw [same,live]
  exact ⟨rfl,rfl⟩

#print axioms expired
#print axioms boundary
#print axioms afterFailure

-- Reuse the actual restore entry twice, including a suspended addition.
def plus := Raw.add tiny (.litInt 3)
def three := [Value.int 3]
def restoredVM (raw : Raw) (q n : Nat) := do
  let bs ← sessionBootRaw raw
  let (st,u) := runBootSession q 1 q bs
  let x ← restoreState bootCfg st
  let y ← restoreState bootCfg st
  let (a,i) ← runRestoredSession bootCfg n 1 n x
  let (b,j) ← runRestoredSession bootCfg n 1 n y
  return (u,i,j,a.finished.map Prod.snd,b.finished.map Prod.snd)

example : restoredVM tiny 0 1 = some (0,1,1,[zeroStack],[zeroStack]) := by rfl
example : restoredVM plus 1 2 = some (1,2,2,[three],[three]) := by rfl

def independent :=
  let a := run tiny 0 (.fresh (v:=zeroStack) 2) [.issue,finish0]
  let b := run tiny 0 (.fresh (v:=zeroStack) 2) [.issue,finish0]
  (a.audit+b.audit,a.work+b.work,a.commits++b.commits,record a.cell,record b.cell)

example : independent = (2,2,[zeroStack,zeroStack],[zeroStack],[zeroStack]) := by rfl

-- A protected record matches both snapshots before the first completion.
def recordOnly (old : Bool) :=
  let a := run plus 2 (.fresh (v:=three) 10) [.issue,.call (.rehold 0 9 1)]
  let b := step plus 2 a.cell (.call (.rehold 1 1 2))
  let c := if old && decide (record a.cell = record b.cell) then a.cell else b.cell
  let z := run plus 2 c (drain c)
  (ticket a.cell,ticket b.cell,a.audit+b.audit+z.audit,a.work+b.work+z.work,
    left z.cell,a.commits++b.commits++z.commits,record z.cell)

example : recordOnly true = (some 2,some 3,5,3,4,[three],[three]) := by rfl
example : recordOnly false = (some 2,some 3,5,3,2,[three],[three]) := by rfl

-- Minimal positive length and the smallest budget for a paid retry here.
def oneFee :=
  let a := step tiny 1 (.fresh (v:=zeroStack) 3) .issue
  let b := step tiny 1 a.cell (.call (.rehold 0 0 0))
  let z := step tiny 1 a.cell finish0
  (a.audit,b.audit,record a.cell,record b.cell,z.work,left z.cell,z.commits)
#eval oneFee
example : oneFee = (1,1,[],[],1,1,[zeroStack]) := by rfl

def slots : Cell v → Nat
  | .active s => s.extra
  | _ => 0

-- One free hold restores a spent allowance under a balance-only equality test.
def balanceOnly (old : Bool) :=
  let a := step tiny 1 (.fresh (v:=zeroStack) 2) .issue
  let b := step tiny 1 a.cell (.call (.rehold 0 9 0))
  let c := if old && decide (left a.cell = left b.cell) then a.cell else b.cell
  let z := step tiny 1 c finish0
  (left a.cell,left b.cell,slots b.cell,slots c,ticket b.cell,ticket c,z.commits)

example : balanceOnly true = (1,1,0,1,some 2,some 1,[zeroStack]) := by rfl
example : balanceOnly false = (1,1,0,0,some 2,some 2,[]) := by rfl

-- Under equality to an earlier snapshot a positive charge is detectable.
theorem equalBalance (r : Raw) (k : Nat) (c : Cell v) (xs : List Cmd)
    (e : left (run r k c xs).cell = left c) :
    (run r k c xs).audit = 0 ∧ (run r k c xs).work = 0 := by
  have h := (many r k c xs).1
  omega

#eval restoredVM tiny 0 1
#eval restoredVM plus 1 2
#eval independent
#eval recordOnly false
#eval recordOnly true
#eval balanceOnly false
#eval balanceOnly true
#print axioms equalBalance
#print axioms indistinguishable
end AxiomVM.Kernel.SingleIssuer.Checkpoint

namespace AxiomVM.Kernel.SingleIssuer.Checkpoint.Image
open AxiomLang
variable {v : List Value}
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512

-- The image supplies no spending rights. The live cell owns the checked session.
def fields (x : KernelState) :=
  (x.ready,x.finished,x.trapped,x.boxes,[x.capacity,x.maxChannels,
   x.maxProcesses,x.maxCode,x.maxEnv,x.maxStackLimit,x.maxCaps])

theorem exactImage (x y : KernelState) : fields x = fields y ↔ x = y := by
  cases x; cases y; simp [fields]

def selectCmd (c : Cell v) (g : Nat) (x : KernelState) : Cmd :=
  match c with
  | .active s =>
    if g = s.rev ∧ fields x = fields s.cur.bs.rs.st then .call (.resume g)
    else .restart
  | _ => .restart

def restoreCall (r : Raw) (k : Nat) (c : Cell v) (g : Nat) (x : KernelState) :=
  step r k c (selectCmd c g x)

theorem refused (r : Raw) (k : Nat) (s : Bank v) (g : Nat) (x : KernelState)
    (bad : g ≠ s.rev ∨ x ≠ s.cur.bs.rs.st) :
    restoreCall r k (.active s) g x = {cell := .active s} := by
  have h : ¬ (g = s.rev ∧ x = s.cur.bs.rs.st) := by
    rintro ⟨a,b⟩
    exact bad.elim (· a) (· b)
  simp [restoreCall,selectCmd,exactImage,h,step]

-- The same image run under the scheduler yields the recorded result and charge.
theorem connected (r : Raw) (k : Nat) (s : Bank v) (x : KernelState)
    (ok : fields x = fields s.cur.bs.rs.st) :
    let n := cost s.cur
    let z := runBudget n 1 n x
    z.1.finished = (s.cur.p.pid,v)::x.finished ∧ z.2 = n ∧
    restoreCall r k (.active s) s.rev x =
      ⟨.sealed v (s.fuel-z.2),0,z.2,0,[v]⟩ := by
  obtain rfl := (exactImage _ _).mp ok
  have h := completes s.cur
  change (finish s.cur).1.finished = _ ∧ (finish s.cur).2 = _ ∧
    restoreCall _ _ _ _ _ = ⟨.sealed v (s.fuel-(finish s.cur).2),0,(finish s.cur).2,0,[v]⟩
  exact ⟨h.2.1,h.2.2,by simp [restoreCall,selectCmd,step,(finalCall s).1,emitted,h.2.2]⟩

theorem across (r : Raw) (k f : Nat) (xs ys : List Cmd) (g : Nat) (x : KernelState) :
    let a := run r k (.fresh (v:=v) f) xs
    let b := restoreCall r k a.cell g x
    let d := run r k b.cell ys
    left d.cell + (a.audit+b.audit+d.audit) + (a.work+b.work+d.work) = f ∧
    record d.cell = a.commits ++ b.commits ++ d.commits ∧
    (a.commits ++ b.commits ++ d.commits).length ≤ 1 := by
  let a := run r k (.fresh (v:=v) f) xs
  have h := checkpoint (v:=v) r k f xs (selectCmd a.cell g x :: ys)
  dsimp only [run,restoreCall,a] at h ⊢
  simp only [List.append_assoc,Nat.add_assoc] at h ⊢
  exact ⟨h.1,h.2.1,Nat.le_trans h.2.2.1 h.2.2.2.1⟩

-- A failed check leaves an identical VM image. Old revision fails;
-- even a relabelled image only runs against the new, charged balance.
theorem chargedImage (r : Raw) (k : Nat) (s : Bank v) (a : Change s)
    (fail : a.event = .failed) :
    let x := s.cur.bs.rs.st
    a.next.cur.bs.rs.st = x ∧
    restoreCall r k (.active a.next) s.rev x = {cell := .active a.next} ∧
    restoreCall r k (.active a.next) a.next.rev x =
      ⟨.sealed v (s.fuel-a.audit-cost s.cur),0,cost s.cur,0,[v]⟩ := by
  obtain ⟨c,_,w⟩ := a.saved fail
  have l := a.ledger
  have e : a.next.fuel = s.fuel-a.audit := by omega
  refine ⟨by rw [c],refused _ _ _ _ _ (.inl (by rw [a.stamp]; omega)),?_⟩
  simp [restoreCall,selectCmd,c,step,(finalCall a.next).1,emitted,e]

def probe (r : Raw) (v : List Value) (f k : Nat) (xs : List Cmd) (b q : Nat) :=
  let a := run r k (.fresh (v:=v) f) (.issue::xs)
  match a.cell with
  | .active s =>
    let x := s.cur.bs.rs.st
    let t := step r k a.cell (.call (.rehold s.rev b q))
    let bad := restoreCall r k t.cell s.rev x
    let good := restoreCall r k bad.cell (s.rev+1) x
    let again := restoreCall r k good.cell (s.rev+1) x
    some (a.audit+t.audit,a.work+good.work,left again.cell,bad.commits,good.commits,again.commits)
  | _ => none

example : probe tiny zeroStack 3 1 [] 0 0 = some (2,1,0,[],[zeroStack],[]) := by rfl
example : probe plus three 10 2 [.call (.rehold 0 9 1)] 1 2 =
    some (5,3,2,[],[three],[]) := by rfl

-- Same revision and expected result, different remaining code.
def swapped :=
  let a := step plus 2 (.fresh (v:=three) 10) .issue
  let x := artifactState [.pushInt 3,.pushInt 0,.add]
  ((bootSession x).isSome,(restoreCall plus 2 a.cell 0 x).commits,
    left (restoreCall plus 2 a.cell 0 x).cell)
example : swapped = (true,[],7) := by rfl
#eval probe tiny zeroStack 3 1 [] 0 0
#eval probe plus three 10 2 [.call (.rehold 0 9 1)] 1 2
#eval swapped
#print axioms exactImage
#print axioms refused
#print axioms connected
#print axioms across
#print axioms chargedImage
end AxiomVM.Kernel.SingleIssuer.Checkpoint.Image

namespace AxiomVM.Kernel.SingleIssuer.Checkpoint.Image.Discard
open AxiomLang
variable {v : List Value}

-- A losing computation ran from the same cell but its state was discarded.
-- Publishing its response is a separate decision from spending its fuel.
structure Batch where
  losing : List Cmd
  publish : Bool
  retained : List Cmd

structure Log (v : List Value) where
  cell : Cell v
  checks : Nat := 0
  work : Nat := 0
  outputs : Nat := 0
  lost : Nat := 0
  leaked : Nat := 0

def traceB (r : Raw) (k : Nat) (c : Cell v) : List Batch → Log v
  | [] => ⟨c,0,0,0,0,0⟩
  | b :: bs =>
    let a := run r k c b.losing
    let w := run r k c b.retained
    let z := traceB r k w.cell bs
    let n := if b.publish then a.commits.length else 0
    ⟨z.cell,a.audit+w.audit+z.checks,a.work+w.work+z.work,
     n+w.commits.length+z.outputs,a.audit+a.work+z.lost,n+z.leaked⟩

theorem discrepancy (r : Raw) (k : Nat) (c : Cell v) (bs : List Batch) :
    let z := traceB r k c bs
    left z.cell + z.checks + z.work = left c + z.lost ∧
    (record c).length + z.outputs = (record z.cell).length + z.leaked := by
  induction bs generalizing c with
  | nil => simp [traceB]
  | cons b bs ih =>
    have h := ih (run r k c b.retained).cell
    have f := (many r k c b.retained).1
    have e := congrArg List.length (many r k c b.retained).2.2.1
    rw [List.length_append] at e
    dsimp only [traceB] at h ⊢
    constructor <;> omega

theorem balanced (r : Raw) (k f : Nat) (bs : List Batch) :
    let z := traceB r k (.fresh (v:=v) f) bs
    (left z.cell + z.checks + z.work = f ∧ z.outputs = (record z.cell).length) ↔
      z.lost = 0 ∧ z.leaked = 0 := by
  have h := discrepancy r k (.fresh (v:=v) f) bs
  dsimp only at h
  rw [show left (Cell.fresh (v:=v) f) = f by rfl,
      show (record (Cell.fresh (v:=v) f)).length = 0 by rfl,Nat.zero_add] at h
  dsimp only
  constructor <;> intro p <;> constructor <;> omega

def counts (z : Log v) :=
  (z.checks,z.work,left z.cell,z.outputs,(record z.cell).length,z.lost,z.leaked)

def race (publish : Bool) :=
  counts (traceB tiny 0 (.fresh (v:=zeroStack) 2)
    [⟨[],false,[.issue]⟩,⟨[finish0],publish,[finish0]⟩])

example : race true = (1,2,0,2,1,1,1) := by rfl
example : race false = (1,2,0,1,1,1,0) := by rfl

def small (discard : Bool) :=
  let fail := Cmd.call (.rehold 0 0 0)
  counts (traceB tiny 1 (.fresh (v:=zeroStack) 3)
    [⟨[],false,[.issue]⟩,if discard then ⟨[fail],false,[finish0]⟩
      else ⟨[],false,[fail,finish0,endAt 1]⟩])

example : small true = (2,1,1,1,1,1,0) := by rfl
example : small false = (2,1,0,1,1,0,0) := by rfl

def large (discard : Bool) :=
  counts (traceB plus 2 (.fresh (v:=three) 10)
    [⟨[],false,[.issue,.call (.rehold 0 9 1)]⟩,
     if discard then ⟨[badCap],false,[endAt 1]⟩
     else ⟨[],false,[badCap,endAt 1,endAt 2]⟩])

example : large true = (5,3,4,1,1,2,0) := by rfl
example : large false = (5,3,2,1,1,0,0) := by rfl

-- Zero discrepancies do not imply that the retry allowance was preserved.
def freeRetry :=
  let a := step tiny 1 (.fresh (v:=zeroStack) 2) .issue
  let cmd := Cmd.call (.rehold 0 9 0)
  let z := traceB tiny 1 a.cell [⟨[cmd],false,[]⟩]
  (counts z,slots z.cell,slots (step tiny 1 a.cell cmd).cell)

example : freeRetry = ((0,0,1,0,0,0,0),1,0) := by rfl

#print axioms discrepancy
#print axioms balanced
end AxiomVM.Kernel.SingleIssuer.Checkpoint.Image.Discard
