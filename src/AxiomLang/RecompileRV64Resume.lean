import AxiomLang.RecompileRV64Schedule

/-! One command between fresh calls. FIFO tails are the resumable cursors.
Only Machine is retained. Receipts and replay are for offline observation. -/

namespace Recompile.RV64.Adaptive.Schedule.Resume

structure Machine where
  a : List Request := []
  b : List Request := []
  slot : Slot := .first
  control : Control := {}
  selector : State := .cold
  calls : Nat := 0
  checks : Nat := 0

def Machine.queue (s : Machine) (t : Bool) := if t then s.b else s.a

def Machine.drained (s : Machine) := s.a.isEmpty && s.b.isEmpty

inductive Command where
  | arrive (j : Job)
  | grant (calls checks : UInt8)
  | configure (o : Offer) (veto : Bool)
  | poll

inductive Receipt where
  | queued (j : Job)
  | funded (calls checks : Nat)
  | policy (events : List Event)
  | refused
  | idle
  | suspended
  | done (j : Job) (credit : Bool) (report : Report)

/-- Cap stored payloads even when the original or offer is malformed. -/
def fits (q : Request) : Bool :=
  decide ((q.source.take 9).length ≤ 8) &&
    q.offer.all (fun o => decide ((o.1.take 5).length ≤ 4))

def debit (w : Work) : Nat := if w = .check then 1 else 0

/-- Both caller permission and available credit are necessary. -/
def issue (q : Request) (credit : Bool) : Request :=
  { q with checkCredit := q.checkCredit && credit }

def serve (s : Machine) (j : Job) (as bs : List Request) : Machine × Receipt :=
  let credit := decide (0 < s.checks)
  let r := step s.selector (issue j.2 credit)
  ({ s with
      a := as, b := bs, slot := s.slot.next, selector := r.next,
      calls := s.calls - 1, checks := s.checks - debit r.work }, .done j credit r)

def poll (s : Machine) : Machine × Receipt :=
  if s.calls = 0 then (s, .suspended)
  else match s.a, s.b with
    | [], [] => (s, .idle)
    | [], b :: bs => serve s (true,b) [] bs
    | a :: as, [] => serve s (false,a) as []
    | a :: as, b :: bs =>
      if turn s.control.running s.slot then serve s (true,b) (a :: as) bs
      else serve s (false,a) as (b :: bs)

/-- Reject overflow atomically. A funded policy attempt spends one check
even on rejection or veto. An empty wallet forces the existing equal fallback. -/
def advance (s : Machine) : Command → Machine × Receipt
  | .arrive j =>
    if s.a.length + s.b.length < 32 && fits j.2 then
      let next := if j.1 then { s with b := s.b ++ [j.2] } else { s with a := s.a ++ [j.2] }
      (next, .queued j)
    else (s, .refused)
  | .grant n k =>
    if s.calls + n.toNat ≤ 32 ∧ s.checks + k.toNat ≤ 32 then
      ({ s with calls := s.calls + n.toNat, checks := s.checks + k.toNat },
       .funded n.toNat k.toNat)
    else (s, .refused)
  | .configure o veto =>
    let p := demand s.a.length s.b.length
    let u := update s.control p o (decide (0 < s.checks)) veto
    ({ s with control := u.1, checks := s.checks - 1 }, .policy u.2)
  | .poll => poll s

def replay : Machine → List Command → Machine × List Receipt
  | s, [] => (s, [])
  | s, c :: cs =>
    let (next,r) := advance s c
    let (last,rs) := replay next cs
    (last, r :: rs)

def Receipt.arrivals : Receipt → List Job
  | .queued j => [j]
  | _ => []

def Receipt.jobs : Receipt → List Job
  | .done j _ _ => [j]
  | _ => []

def Receipt.issued : Receipt → List Request
  | .done j credit _ => [issue j.2 credit]
  | _ => []

def Receipt.reports : Receipt → List Report
  | .done _ _ r => [r]
  | _ => []

def Receipt.outputs : Receipt → List (Bool × Result)
  | .done j _ r => [(j.1, observe j.2.live r.result)]
  | _ => []

def Receipt.grantCalls : Receipt → Nat
  | .funded n _ => n
  | _ => 0

def Receipt.grantChecks : Receipt → Nat
  | .funded _ k => k
  | _ => 0

def Receipt.spent : Receipt → Nat
  | .policy es => (es.filter (fun e => e == .added || e == .rejected)).length
  | .done _ _ r => debit r.work
  | _ => 0

def Receipt.events : Receipt → List Event
  | .policy es => es
  | _ => []

def Receipt.observations : Receipt → Nat
  | .policy _ => 1
  | _ => 0

/-- Charge a common command screen even for refused arrivals and empty
polls. The existing tariff separately prices each lifecycle event. -/
def scheduler (p : Tariff) (rs : List Receipt) : Nat :=
  rs.length * p.screen +
    p.scheduler (rs.map Receipt.observations).sum (rs.flatMap Receipt.events)
      (rs.flatMap Receipt.jobs)

def total (p : Tariff) (rs : List Receipt) : Nat :=
  scheduler p rs + p.calls.total (rs.flatMap Receipt.reports)

end Recompile.RV64.Adaptive.Schedule.Resume
