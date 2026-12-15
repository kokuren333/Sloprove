import AxiomLang.RecompileRV64Cooldown

open Recompile.RV64.Adaptive.Rolling

namespace Recompile.RV64.Adaptive.Schedule.Resume.Fair

/-- Keep one session per immutable bank, pin and strategy. -/
structure Session where
  state : Tracker := {}
  phase : Phase := .builtin

def Session.policy (s : Session) (pin : PolicyId) :=
  (Live.mk s.state.queues s.phase).policy pin

/-- Only the optimization history depends on the active service contract.
Both queues share this setting. Neither grant nor FIFO belongs to it. -/
def invalidate (s : Tracker) : Tracker :=
  ⟨suspend (suspend s.queues false) true,.clear,.clear⟩

/-- Use one plan and one private mixed service, including any retry. -/
def sessionService (bank : Table) (p : Strategy) (q : Quantum) (s : Tracker)
    (t : Bool) : Selection :=
  let l := s.queues.line t
  let depth := (s.queues.line (!t)).depth
  let d := plan q s.queues.active t depth
  let m := selectMode p s t
  let o := Stride.mixed m l.cache (bank t l.cursor)
  let e : Publication := ⟨t,l.cursor,d.tag,decide (0 < depth),d.waited,o⟩
  let u := s.queues.put t { l with cursor := l.cursor + 1, cache := o.next }
  ⟨{ learn p s (.work .poll) (some e) with queues := { u with active := d.next } },
    some e,m.slides⟩

structure SessionReceipt where
  next : Session
  event : Option Event
  publication : Option Publication
  probed : Bool
  cleared : Bool

/-- One serialized command. Poll reserves a full window and possible
retry. Management is publication-free, even on activation failure. -/
def sessionTick (bank : Table) (pin : PolicyId) (p : Strategy) (s : Session) :
    Command → SessionReceipt
  | .manage op =>
    let (phase,event) := change pin s.phase op
    let next := { s with phase }
    let reset := s.policy pin != next.policy pin
    ⟨{ next with state := if reset then invalidate s.state else s.state },some event,none,false,reset⟩
  | .work a =>
    let r : Selection := match a with
      | .poll =>
        let t := pick s.state.queues
        if (s.state.queues.line t).depth = 0 then ⟨s.state,none,false⟩
        else sessionService bank p (s.policy pin) s.state t
      | _ => selectTick bank p s.state (.work a)
    ⟨⟨r.next,s.phase⟩,none,r.publication,r.probed,false⟩

/-- Offline counters only. Charge both slots even if already empty. -/
structure SessionLog where
  last : Session
  events : List Publication
  probes : Nat
  resets : Nat
  controls : List Event
  builtinGrants : Nat

def sessionRun (bank : Table) (pin : PolicyId) (p : Strategy) :
    Session → List Command → SessionLog
  | s, [] => ⟨s,[],0,0,[],0⟩
  | s, c :: cs =>
    let r := sessionTick bank pin p s c
    let tail := sessionRun bank pin p r.next cs
    let fixed := s.policy pin == .four && r.publication.any (·.tag != 0)
    ⟨tail.last,r.publication.toList ++ tail.events,r.probed.toNat + tail.probes,
      r.cleared.toNat + tail.resets,r.event.toList ++ tail.controls,
      fixed.toNat + tail.builtinGrants⟩

def sessionOps (cs : List Command) (r : SessionLog) :=
  feedbackOps (cs.map fun c => .work c.action) ⟨r.last.state,r.events,r.probes⟩ + 2 * r.resets

/-- Same mixed and lifecycle prices as the separate replays. Count every
command once. Builtin dispatches avoid the two-unit FAIR depth read. -/
def sessionCost (unit : Nat) (p : Strategy) (cs : List Command) (r : SessionLog) :=
  let rates : Schedule.Tariff := ⟨⟨4,10,2,8,2,5⟩,2,3,4,1,5,3,1,6⟩
  let prices : Rolling.Tariff := ⟨rates.calls,3,10,4,3,1⟩
  let work := mixedCost prices .compact (cs.map fun c => .work c.action) r.events
  let polls := cs.countP fun c => match c with | .work .poll => true | _ => false
  let extra := match p with | .fixed _ _ => 0 | .feedback => sessionOps cs r
  work - rates.observation * r.builtinGrants + prices.probe * r.probes +
    rates.reuse * polls + (r.controls.map rates.event).sum +
    prices.install * (2 * r.resets) + unit * extra

end Recompile.RV64.Adaptive.Schedule.Resume.Fair
