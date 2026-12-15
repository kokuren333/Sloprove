import AxiomLang.RecompileRV64Predicate

/-! Four-of-eight alarm. Only the caller chooses the policy. The diagnostic
trace stays private and the exact-count service is unchanged. -/

open Recompile.RV64.Adaptive
open Recompile.Wasm (Bytes)

namespace Recompile.RV64.Predicate.Monitor

inductive Policy where
  | full
  | early
  | adaptive
deriving DecidableEq, Repr

def acceptBatch (b : Bytes) (qs : List Request) : Bool :=
  decide ((qs.take 9).length = 8) && ready b qs

structure Event where
  veto : Bool
  pair : Bool
  work : Work

def Event.words (e : Event) : Nat := if e.pair then 2 else 1

structure Audit where
  next : State
  alarm : Bool
  events : List Event

/-- The fixed policies have a prevalidated single. A veto has priority
over it. Only adaptive calls can update the selector. -/
def call (p : Policy) (s : State) (q : Request) : State × Result × Event :=
  if p = .adaptive then
    let r := Adaptive.step s q
    (r.next, r.result, ⟨q.veto, !r.next.ready, r.work⟩)
  else
    let result := if q.veto then reference q else exec target 1 (word q.input.toInt) q.scratch
    (s, result, ⟨q.veto, q.veto, .skip⟩)

/-- Internal worker. The residual budget counts samples, independently
of the fuel on each block. Fail closed on an unexpected observation. -/
def scan (p : Policy) (s : State) (hits left : Nat) : List Request → Option Audit
  | [] => some ⟨s, decide (4 ≤ hits), []⟩
  | q :: qs => do
    if p ≠ .full ∧ (4 ≤ hits ∨ hits + left < 4) then
      return ⟨s, decide (4 ≤ hits), []⟩
    let (t, result, event) := call p s q
    let (a, _, k) ← result
    guard (k = 0 ∧ a.toNat ≤ 1)
    let suffix ← scan p t (hits + a.toNat) (left - 1) qs
    return {suffix with events := event :: suffix.events}

def audit (p : Policy) (s : State) (b : Bytes) (qs : List Request) : Option Audit :=
  if acceptBatch b qs then scan p s 0 8 qs else none

/-- One publication at the batch boundary. No partial count is exported. -/
def run (p : Policy) (s : State) (b : Bytes) (qs : List Request) : State × Option Bool :=
  match audit p s b qs with
  | none => (s, none)
  | some a => (a.next, some a.alarm)

structure Tariff extends Prices where
  admission : Nat
  publish : Nat
  stop : Nat
  select : Nat

/-- One word per visited request plus another on veto. -/
def Tariff.base (t : Tariff) (vs : List Bool) : Nat :=
  t.setup + t.admission + t.publish + vs.length * (t.dispatch + t.wordCost) +
    vs.count true * (t.recovery + t.wordCost)

/-- A non-veto pair consumes one extra word. Validation and reuse
are charged even if the caller vetoes a prepared decision. -/
def Tariff.extra (t : Tariff) (e : Event) : Nat :=
  (if e.pair && !e.veto then t.wordCost else 0) +
    match e.work with
    | .skip => 0
    | .check => t.validation
    | .reuse => t.reuse

def Tariff.premium (t : Tariff) (p : Policy) (es : List Event) : Nat :=
  (if p = .adaptive then es.length * t.select else 0) + (es.map t.extra).sum

/-- For eight admitted samples the guard runs before each call and
again on a nonempty skipped suffix. Full mode has no threshold guard. -/
def probes (p : Policy) (n : Nat) : Nat :=
  if p = .full then 0 else min (n + 1) 8

def Tariff.total (t : Tariff) (p : Policy) (es : List Event) : Nat :=
  t.base (es.map Event.veto) + probes p es.length * t.stop +
    t.premium p es

end Recompile.RV64.Predicate.Monitor
