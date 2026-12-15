import AxiomLang.RecompileRV64Adaptive

/-! Two finite FIFO bursts at a fresh boundary. False denotes A, true denotes B. -/

namespace Recompile.RV64.Adaptive.Schedule

inductive Policy where
  | equal
  | favorA
  | favorB
deriving DecidableEq, Repr

/-- Version and two weights. No executable payload. -/
structure Offer where
  version : UInt8
  a : UInt8
  b : UInt8
deriving DecidableEq

def encode : Policy → Offer
  | .equal => ⟨1,1,1⟩
  | .favorA => ⟨1,3,1⟩
  | .favorB => ⟨1,1,3⟩

structure Control where
  running : Policy := .equal
  staged : Option Policy := none
deriving DecidableEq, Repr

inductive Action where
  | add (data : Offer) (credit : Bool)
  | enable (veto : Bool)
  | disable
  | revert
  | keep

inductive Event where
  | added
  | enabled
  | disabled
  | reverted
  | reused
  | exhausted
  | rejected
  | rolledBack
deriving DecidableEq, Repr

/-- Only data is untrusted. The caller pins intent independently at both checks.
A rejected update clears the pending slot as well as the active override. -/
def transition (c : Control) (intent : Policy) : Action → Control × Event
  | .add data credit =>
    if !credit then ({}, .exhausted)
    else if data = encode intent then ({ c with staged := some intent }, .added)
    else ({}, .rejected)
  | .enable veto =>
    if veto then ({}, .rolledBack)
    else if c.staged = some intent then (⟨intent, some intent⟩, .enabled)
    else ({}, .rejected)
  | .disable => ({ c with running := .equal }, .disabled)
  | .revert => ({}, .reverted)
  | .keep =>
    if c.running = intent then (c, .reused) else ({}, .rejected)

/-- Atomic boundary transaction. Never enable a stale slot after a failed add. -/
def update (c : Control) (intent : Policy) (data : Offer) (credit veto : Bool) :
    Control × List Event :=
  let (staged, e) := transition c intent (.add data credit)
  if e = .added then
    let (out, f) := transition staged intent (.enable veto)
    (out, [e,f])
  else (staged, [e])

/-- Observe both queue depths once on admission. Ties use equal rotation. -/
def demand (a b : Nat) : Policy :=
  if a > b then .favorA else if b > a then .favorB else .equal

inductive Slot where
  | first
  | second
  | third
  | fourth
deriving DecidableEq

def Slot.next : Slot → Slot
  | .first => .second
  | .second => .third
  | .third => .fourth
  | .fourth => .first

def turn (p : Policy) : Slot → Bool
  | .first => false
  | .second => true
  | .third => decide (p = .favorB)
  | .fourth => decide (p ≠ .favorA)

abbrev Job := Bool × Request

/-- Work conserving. Once a queue drains, all remaining slots go to its peer. -/
def order (p : Policy) : Nat → Slot → List Request → List Request → List Job
  | 0, _, _, _ => []
  | n+1, _, [], bs => (bs.take (n+1)).map (true, ·)
  | n+1, _, a :: as, [] => ((a :: as).take (n+1)).map (false, ·)
  | n+1, s, a :: as, b :: bs =>
    if turn p s then (true,b) :: order p n s.next (a :: as) bs
    else (false,a) :: order p n s.next as (b :: bs)

/-- Reject the entire burst before dispatch. Inspect at most 33 cells per queue. -/
def batch (c : Control) (as bs : List Request) : Option (List Job) :=
  if (as.take 33).length + (bs.take 33).length ≤ 32 then
    some (order c.running 32 .first as bs)
  else none

structure Frame where
  control : Control
  events : List Event
  jobs : List Job

/-- One observed burst, at most one offer and two lifecycle events. The guest
derives intent from its own queues. A refused burst returns no state to install. -/
def respond (c : Control) (as bs : List Request) (o : Offer) (credit veto : Bool) :
    Option Frame := do
  let intent := demand (as.take 33).length (bs.take 33).length
  let (next, events) := update c intent o credit veto
  let js ← batch next as bs
  return ⟨next, events, js⟩

def project {α : Type} (t : Bool) (xs : List (Bool × α)) : List α :=
  (xs.filter fun j => j.1 == t).map Prod.snd

/-- The only publication is a tagged observation, including any refusal. -/
def publish (s : State) (jobs : List Job) : List (Bool × Result) :=
  jobs.zipWith (fun j r => (j.1, observe j.2.live r.result))
    (trace s (jobs.map Prod.snd))

/-- Fold the published a0 values of one task. A refusal invalidates its count. -/
def alerts : List Result → Option Nat
  | [] => some 0
  | none :: _ => none
  | some (a,_,_) :: rs => (alerts rs).map (a.toNat + ·)

/-- Sum of the fuel exported for actual blocks, zero on refusal. -/
def words (rs : List Report) : Nat :=
  (rs.map fun r => ((r.block.map Prod.snd).getD 0)).sum

/-- Count task changes including across consecutive bursts, no initial switch. -/
def switches : Option Bool → List Job → Nat
  | _, [] => 0
  | prev, j :: js =>
    (if prev = some (!j.1) then 1 else 0) + switches (some j.1) js

structure Tariff where
  calls : Prices
  observation : Nat
  dispatch : Nat
  taskChange : Nat
  screen : Nat
  validate : Nat
  activate : Nat
  reuse : Nat
  recover : Nat

def Tariff.event (p : Tariff) (e : Event) : Nat :=
  p.screen + match e with
  | .added => p.validate
  | .rejected => p.validate + p.recover
  | .enabled | .disabled => p.activate
  | .reused => p.reuse
  | .rolledBack => p.activate + p.recover
  | .reverted => p.recover
  | .exhausted => p.recover

def Tariff.scheduler (p : Tariff) (observations : Nat) (events : List Event)
    (jobs : List Job) : Nat :=
  observations * p.observation + (events.map p.event).sum +
    jobs.length * p.dispatch + switches none jobs * p.taskChange

def Tariff.total (p : Tariff) (observations : Nat) (events : List Event)
    (jobs : List Job) : Nat :=
  p.scheduler observations events jobs + p.calls.total (trace .cold (jobs.map Prod.snd))

end Recompile.RV64.Adaptive.Schedule
