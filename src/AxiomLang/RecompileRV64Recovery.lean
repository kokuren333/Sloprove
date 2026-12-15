import AxiomLang.RecompileRV64Probe

/-! Serialized four-of-eight alarm publication. Only the caller supplies
the schedule and the two optional offline fault injections. -/

open Recompile.RV64.Adaptive

namespace Recompile.RV64.Predicate.Monitor.Probe.Recovery

inductive Mode where
  | probe
  | early
  | full
deriving DecidableEq, Repr

def selectMode (m : Mode) (d : Counter) : Policy :=
  match m with
  | .probe => policy d
  | .early => .early
  | .full => .full

structure Trial where
  batch : Batch
  flipFirst : Bool := false
  flipRetry : Bool := false

/-- Private diagnostics. Either refusal terminates the stream. -/
inductive Outcome where
  | denied
  | failed
  | published (bit retried : Bool)
deriving DecidableEq, Repr

/-- Run only the admitted original pairs at their original fuel. -/
def retryPairs (qs : List Request) : Option Bool :=
  (Schedule.alerts (qs.map fun q => observe q.live (reference q))).map (fun n => decide (4 ≤ n))

def inject (flip bit : Bool) := if flip then !bit else bit

/-- Recheck admission before any work. Neither private result can update
the counter until it agrees with the caller's independent signed count.
A recovered full scan consumes a countdown slot but cannot arm a probe. -/
def attempt (m : Mode) (d : Counter) (x : Trial) : Counter × Outcome :=
  let b := x.batch
  match audit (selectMode m d) .cold b.source b.requests with
  | none => (d, .denied)
  | some a =>
    let wanted := decide (4 ≤ (b.requests.filter (fun q => q.input.toInt < 7)).length)
    let first := inject x.flipFirst a.alarm
    if first = wanted then
      (if m = .probe then advance d a.events.length else d, .published first false)
    else
      match retryPairs b.requests with
      | none => (d, .failed)
      | some bit =>
        let second := inject x.flipRetry bit
        if second = wanted then
          (if m = .probe then advance d 0 else d, .published second true)
        else (d, .failed)

/-- Offline log. A live caller retains only the counter and stops on
refusal. No speculative execution of the suffix. -/
structure Entry where
  before : Counter
  trial : Trial
  after : Counter
  outcome : Outcome

def replay (m : Mode) : Counter → List Trial → List Entry
  | _, [] => []
  | d, x :: xs =>
    let (next, result) := attempt m d x
    ⟨d,x,next,result⟩ :: match result with
      | .published .. => replay m next xs
      | _ => []

def publications (os : List Outcome) : List Bool :=
  os.filterMap fun o => match o with
    | .published b _ => some b
    | _ => none

def retries : Outcome → Nat
  | .failed | .published _ true => 1
  | _ => 0

def faults (o : Outcome) := retries o + if o = .failed then 1 else 0

end Recompile.RV64.Predicate.Monitor.Probe.Recovery
