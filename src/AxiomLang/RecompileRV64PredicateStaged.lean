import AxiomLang.RecompileRV64PredicateInterleave

open Recompile.RV64.Adaptive.Schedule.Resume.Fair (System Dispatch pick plan)
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged

structure Policy where
  dynamic : Bool
  yield12 : Bool
deriving Repr

structure Progress where
  a : Nat := 0
  b : Nat := 0
  active : Dispatch := {}
deriving DecidableEq, Repr

def Progress.ready (s : Progress) : System :=
  let n := s.a + s.b
  { a := { cursor := s.a, released := if n < 12 then 8 else 16 }
    b := { cursor := s.b, released := if n < 5 then 0 else if n < 12 then 4 else
      if n < 28 then 12 else 16 }
    active := s.active }

structure Ticket where
  job : Bool
  ordinal : Nat
  tag : Nat
  waited : Nat
deriving DecidableEq, Repr

/-- The proposed successor is private until installation. At publication
12 the yield profile discards the balance and prefers the peer. -/
def issue (p : Policy) (s : Progress) : Ticket × Progress :=
  let r := s.ready
  let j := pick r
  let d := plan (if p.dynamic then .fair else .four) s.active j (r.line (!j)).depth
  let next := if p.yield12 && s.a + s.b == 11 then ⟨!j,0,0⟩ else d.next
  (⟨j,(r.line j).cursor,d.tag,d.waited⟩,
   ⟨if j then s.a else s.a+1, if j then s.b+1 else s.b, next⟩)

structure Receipt where
  log : Log
  tickets : List Ticket

def Receipt.committed (r : Receipt) :=
  if r.log.failed.isSome then r.tickets.dropLast else r.tickets

def Receipt.complete (r : Receipt) := r.log.failed.isNone && r.tickets.length == 32

def pop (j : Bool) (a b : List Trial) : Option (Trial × List Trial × List Trial) :=
  if j then b.head?.map (fun x => (x,a,b.tail))
  else a.head?.map (fun x => (x,a.tail,b))

/-- Only service of a checked FIFO head can advance the release clock.
A terminal attempt is charged even when it starts a new dispatch. -/
def drive (p : Policy) (m : Modes) :
    Nat → Progress → Slots → List Trial → List Trial → Receipt
  | 0, _, slots, _, _ => ⟨⟨slots,none,[]⟩,[]⟩
  | n+1, s, slots, a, b =>
    let (t,next) := issue p s
    match pop t.job a b with
    | none => ⟨⟨slots,none,[]⟩,[]⟩
    | some (x,xs,ys) =>
      let u := attempt (m t.job) (slots t.job) x
      match u.install with
      | none => ⟨⟨slots,some t.job,[(t.job,u)]⟩,[t]⟩
      | some c =>
        let r := drive p m n next (replace slots t.job c) xs ys
        ⟨{ r.log with events := (t.job,u) :: r.log.events }, t :: r.tickets⟩

def prepare (q : Request) : Option Prepared := do
  let w ← preparePair q
  guard (w.left.length = 16 ∧ w.right.length = 16)
  return w

def service (p : Policy) (m : Modes) (w : Prepared) :=
  drive p m 32 {} (fun _ => none) w.left w.right

def replayStaged (p : Policy) (old : Scores) (q : Request) : Scores × Option Receipt :=
  match prepare q with
  | none => (old,none)
  | some w =>
    let r := service p (learned old) w
    (if r.complete then w.candidate else old, some r)

/-- Replace the per-window dispatch rate with poll and readiness costs.
Charge releases only as they become visible, including the initial eight. -/
def price (t : Tariff) (p : Policy) (q : Request) (m : Modes) (r : Receipt) :=
  let n := r.committed.length
  let releases := 8 + (if 5 ≤ n then 4 else 0) + (if 12 ≤ n then 16 else 0) +
    (if 28 ≤ n then 4 else 0)
  let starts := r.tickets.countP (·.tag != 0)
  let poll := { t.base.rates with dispatch := 2 }
  units { t with base.rates := poll } 4 q m r.log + releases +
    (3 + if p.dynamic then 2 else 0) * starts

end Recompile.RV64.Predicate.CountReplay.Learning.Interleave.Staged
