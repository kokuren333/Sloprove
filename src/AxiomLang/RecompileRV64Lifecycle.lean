import AxiomLang.RecompileRV64Fair

/-! A single preverified scheduling extension. Control commands do not spend
window reservations. Only the policy identifier comes from the proposer. -/

namespace Recompile.RV64.Adaptive.Schedule.Resume.Fair

structure PolicyId where
  version : UInt8
  limit : UInt8
deriving DecidableEq, Repr

def fairId : PolicyId := ⟨1, 2⟩

inductive Phase where
  | builtin | staged | enabled
deriving DecidableEq, Repr

inductive Change where
  | add (offer : PolicyId) (credit : Bool)
  | enable (credit veto : Bool)
  | disable
  | revert

/-- The slot can hold only FAIR 2. Re-adding the same enabled policy
does not change it. Refusal cancels both staged and active overrides. -/
def change (pin : PolicyId) (p : Phase) : Change → Phase × Event
  | .add offer credit =>
    if !credit then (.builtin, .exhausted)
    else if offer = pin ∧ pin = fairId then
      (if p = .enabled then .enabled else .staged, .added)
    else (.builtin, .rejected)
  | .enable credit veto =>
    if !credit then (.builtin, .exhausted)
    else if veto then (.builtin, .rolledBack)
    else if p ≠ .builtin ∧ pin = fairId then (.enabled, .enabled)
    else (.builtin, .rejected)
  | .disable => (if p = .builtin then .builtin else .staged, .disabled)
  | .revert => (.builtin, .reverted)

structure Live where
  queues : System := {}
  phase : Phase := .builtin

def Live.policy (s : Live) (pin : PolicyId) : Quantum :=
  if s.phase = .enabled ∧ pin = fairId then .fair else .four

inductive Command where
  | manage (op : Change)
  | work (action : Action)

def Command.action : Command → Action
  | .manage _ => .pause
  | .work a => a

structure Receipt where
  next : Live
  event : Option Event
  publication : Option Publication

/-- Keep the returned live state once. A poll reserves one complete
window including recovery. The grant is read only at a fresh dispatch. -/
def liveTick (bank : Table) (pin : PolicyId) (s : Live) (c : Command) : Receipt :=
  let (p, event) := match c with
    | .manage op => let (p, e) := change pin s.phase op; (p, some e)
    | .work _ => (s.phase, none)
  let r := tick bank (s.policy pin) s.queues c.action
  ⟨⟨r.1, p⟩, event, r.2⟩

/-- Offline projection onto application publications. Control events
are available separately on each liveTick receipt. -/
def lifecycle (bank : Table) (pin : PolicyId) : Live → List Command → Live × List Publication
  | s, [] => (s, [])
  | s, c :: cs =>
    let r := liveTick bank pin s c
    let tail := lifecycle bank pin r.next cs
    (tail.1, r.publication.toList ++ tail.2)

/-- Cold fixed deployments process the same work requests without an
extension slot. Their application contract excludes management telemetry. -/
def workload (cs : List Command) : List Action :=
  cs.filterMap fun c => match c with
    | .work a => some a
    | .manage _ => none

/-- Additional charge over common work commands. Include control input,
event processing, poll selection and FAIR depth observations. -/
def premium (p : Schedule.Tariff) (bank : Table) (pin : PolicyId) : Live → List Command → Nat
  | _, [] => 0
  | s, c :: cs =>
    let r := liveTick bank pin s c
    let charge := match c with
      | .manage _ => 1 + ((r.event.map p.event).getD 0)
      | .work .poll => p.reuse +
        if s.policy pin == .fair && r.publication.any (·.tag != 0) then p.observation else 0
      | _ => 0
    charge + premium p bank pin r.next cs

def dispatches (es : List Publication) := es.countP (·.tag != 0)
def changes (es : List Publication) := (es.zip es.tail).countP (fun x => x.1.job != x.2.job)

def serviceCost (p : Rolling.Tariff) (es : List Publication) :=
  p.total .rolling (es.map Publication.result) + p.calls.setup

def bill (p : Rolling.Tariff) (rates : Schedule.Tariff) (work : List Action)
    (es : List Publication) (extra : Nat) :=
  serviceCost p es + work.length + es.length + rates.dispatch * dispatches es +
    rates.taskChange * changes es + extra

end Recompile.RV64.Adaptive.Schedule.Resume.Fair
