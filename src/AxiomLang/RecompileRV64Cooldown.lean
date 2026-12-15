import AxiomLang.RecompileRV64Mixed

open Recompile.RV64.Adaptive.Rolling

namespace Recompile.RV64.Adaptive.Schedule.Resume.Fair

/-- Encode the miss streak and the remaining bypass count together. -/
inductive Cooldown where
  | clear | missed | skipTwo | skipOne
deriving DecidableEq, Repr

def Cooldown.mode : Cooldown → Mode
  | .clear | .missed => .rolling
  | .skipTwo | .skipOne => .compact

/-- Count only populated rolling misses. A vetoed probe contributes no
evidence. A compact service consumes one turn even if recovery was needed. -/
def Cooldown.advance (s : Cooldown) (populated : Bool) (o : Outcome) : Cooldown :=
  match s with
  | .skipTwo => .skipOne
  | .skipOne => .clear
  | _ => if populated && !o.slid && !o.recovered then
           if s = .missed then .skipTwo else .missed
         else .clear

inductive Strategy where
  | fixed (rollA rollB : Bool)
  | feedback
deriving DecidableEq, Repr

structure Tracker where
  queues : System := {}
  a : Cooldown := .clear
  b : Cooldown := .clear

def Tracker.get (s : Tracker) (t : Bool) := if t then s.b else s.a

def Tracker.set (s : Tracker) (t : Bool) (v : Cooldown) :=
  if t then { s with b := v } else { s with a := v }

def selectMode (p : Strategy) (s : Tracker) (t : Bool) : Mode :=
  match p with
  | .fixed a b => if (if t then b else a) then .rolling else .compact
  | .feedback => (s.get t).mode

def learn (p : Strategy) (s : Tracker) (c : MixedAction) (e : Option Publication) :=
  match p, c, e with
  | .feedback, .suspend t, _ => s.set t .clear
  | .feedback, .work .poll, some x =>
    s.set x.job ((s.get x.job).advance (s.queues.line x.job).cache.isSome x.result)
  | _, _, _ => s

structure Selection where
  next : Tracker
  publication : Option Publication
  probed : Bool

/-- Single funded boundary. Select before inspecting the new window.
Only retain next. The publication and probe flag are replay evidence. -/
def selectTick (bank : Table) (p : Strategy) (s : Tracker) (c : MixedAction) : Selection :=
  let m := match c with
    | .work .poll => selectMode p s (pick s.queues)
    | _ => Mode.compact
  let r := mixedTick bank m s.queues c
  ⟨{ learn p s c r.2 with queues := r.1 },r.2,r.2.isSome && m.slides⟩

structure Replay where
  last : Tracker
  events : List Publication
  probes : Nat

def selectRun (bank : Table) (p : Strategy) : Tracker → List MixedAction → Replay
  | s, [] => ⟨s,[],0⟩
  | s, c :: cs =>
    let r := selectTick bank p s c
    let rest := selectRun bank p r.next cs
    ⟨rest.last,r.publication.toList ++ rest.events,r.probed.toNat + rest.probes⟩

def feedbackOps (cs : List MixedAction) (r : Replay) :=
  let readsOrResets := cs.countP fun c => match c with
    | .work .poll | .suspend _ => true
    | _ => false
  2 + readsOrResets + r.events.length

/-- Keep the mixed tariff, replacing its uniform probe charge with actual
rolling reservations. Price feedback initialization, reads and writes
separately, including empty polls and explicit resets. -/
def selectCost (price : Rolling.Tariff) (unit : Nat) (p : Strategy)
    (cs : List MixedAction) (r : Replay) : Nat :=
  let extra := match p with
    | .fixed _ _ => 0
    | .feedback => feedbackOps cs r
  mixedCost price .compact cs r.events + price.probe * r.probes + unit * extra

end Recompile.RV64.Adaptive.Schedule.Resume.Fair
