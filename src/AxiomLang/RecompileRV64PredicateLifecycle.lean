import AxiomLang.RecompileRV64PredicateStaged

open Recompile.RV64.Adaptive (original target)
open Recompile.RV64.Adaptive.Rolling (Cache Mode)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged.Lifecycle

def policy : Policy := ⟨false,true⟩

/-- The only undo target while paused is the pinned rolling policy.
There is no representation of saved slots in the paused state. -/
inductive Bank where
  | active (slots : Slots)
  | paused

def empty := Bank.active (fun _ => none)

def Bank.slots : Bank → Slots
  | .active s => s
  | .paused => fun _ => none

def Bank.mode : Bank → Mode
  | .active _ => .rolling
  | .paused => .compact

inductive Event where
  | idle | disabled | rejected | restored
deriving DecidableEq, Repr

/-- A private two-bit diagnostic. Interchange the entering bits in the
failed trial, preserving the sum but changing the next outgoing bit order. -/
def diagnostic (inject : Bool) : Option (List Bool × Nat) := do
  guard (recompile original false 2 = some (target,1))
  let edge ← exec target 1 (word 7) 100
  let below ← exec target 1 (word 6) 100
  guard (edge = (0,100,0) ∧ below = (1,100,0))
  let bits := [edge.1 == 1,below.1 == 1]
  let base : Cache := ⟨0,0,List.replicate 7 0,List.replicate 8 true,8,.cold⟩
  return Adaptive.Rolling.Stride.extend base 2 (if inject then bits.reverse else bits)

def probe (inject : Bool) : Bool :=
  diagnostic inject == some (List.replicate 6 true ++ [false,true],7)

def activate (b : Bank) (inject : Bool) : Bank × Event :=
  match b with
  | .active _ => (b,.rejected)
  | .paused => if probe inject then (empty,.restored) else (b,.rejected)

def boundary (n : Nat) (b : Bank) : Bank × Event :=
  if n = 12 then (.paused,.disabled)
  else if n = 14 then activate b true
  else if n = 16 then activate b false
  else (b,.idle)

/-- Keep only a freshly checked selector or one carried by a checked hit.
A cold original retry may publish a count but cannot seed rolling reuse. -/
def save (b : Bank) (j : Bool) (c : Cache) : Bank :=
  match b with
  | .paused => .paused
  | .active s => .active fun k =>
    if j = k then (if c.selector.ready then some c else none) else s k

structure Audit where
  mode : Mode
  after : Bank
  event : Event

def finish (n : Nat) (b : Bank) (j : Bool) (a : Attempt) : Audit :=
  match a.install with
  | none => ⟨b.mode,b,.idle⟩
  | some c =>
    let (next,e) := boundary n (save b j c)
    ⟨b.mode,next,e⟩

structure Result where
  receipt : Receipt
  audit : List Audit

def stop (b : Bank) (failed : Option Bool) : Result := ⟨⟨⟨b.slots,failed,[]⟩,[]⟩,[]⟩

def record (t : Ticket) (a : Attempt) (u : Audit) (r : Result) : Result :=
  let l := r.receipt.log
  ⟨⟨{ l with events := (t.job,a) :: l.events },t :: r.receipt.tickets⟩,u :: r.audit⟩

/-- Management runs after installation only, before the next fresh poll.
Audit rows and the final bank are offline observations, never request inputs. -/
def runQueue : Nat → Progress → Bank → List Trial → List Trial → Result
  | 0, _, b, _, _ => stop b none
  | n+1, s, b, xs, ys =>
    let (t,next) := issue policy s
    match pop t.job xs ys with
    | none => stop b none
    | some (x,us,vs) =>
      let a := attempt b.mode (b.slots t.job) x
      let u := finish (s.a+s.b+1) b t.job a
      let rest := match a.install with
        | none => stop b (some t.job)
        | some _ => runQueue n next u.after us vs
      record t a u rest

def execute (w : Prepared) := runQueue 32 {} empty w.left w.right

def replayLifecycle (old : Scores) (q : Request) : Scores × Option Result :=
  match prepare q with
  | none => (old,none)
  | some w =>
    let r := execute w
    (if r.receipt.complete then w.candidate else old,some r)

/-- Staged compact pricing charges every actual report, shift and recovery.
Add only reached rolling lookups and management. Both diagnostics have a
separate reservation, independent of the application body budgets. -/
def premium (t : Tariff) (u : Audit) :=
  let p := t.base.rates.work
  let test := p.calls.validation + 2 * (p.calls.dispatch + p.calls.wordCost + p.fold) +
    2 * p.shift + t.base.rates.compare
  1 + (if u.mode.slides then p.probe else 0) + match u.event with
    | .idle => 0
    | .disabled => 1 + 2 * p.install
    | .rejected => 1 + test + t.base.rates.refusal
    | .restored => 1 + test + 2 * p.install

def bill (t : Tariff) (q : Request) (r : Result) :=
  price t policy q (modes .compact .compact) r.receipt + (r.audit.map (premium t)).sum +
    t.trainPair + (if r.receipt.complete then t.publishPair else 0)

end Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged.Lifecycle
