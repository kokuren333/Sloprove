import AxiomLang.RecompileRV64PredicateScores

/-! Both queues are released at entry. Use the fixed one-window grant of
FAIR 2, with A preferred initially. The caller owns the order and faults. -/
open Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace Recompile.RV64.Predicate.CountReplay.Learning.Interleave

abbrev Grant := Bool × Trial
abbrev Modes := Bool → Mode
abbrev Slots := Bool → Option Cache

def weave : List Trial → List Trial → List Grant
  | [], ys => ys.map (Prod.mk true)
  | x :: xs, [] => (false,x) :: xs.map (Prod.mk false)
  | x :: xs, y :: ys => (false,x) :: (true,y) :: weave xs ys

def modes (a b : Mode) : Modes := fun j => if j then b else a

def learned (s : Scores) := modes (choose s.left) (choose s.right)

structure Log where
  slots : Slots
  failed : Option Bool
  events : List (Bool × Attempt)

def Log.job (r : Log) (j : Bool) : Run :=
  ⟨r.slots j,r.failed == some j,
    r.events.filterMap fun (k,a) => if k = j then some (some a) else none⟩

def Log.trace (r : Log) := r.events.map fun (j,a) => (j,mark (some a))

def replace (s : Slots) (j : Bool) (c : Cache) : Slots :=
  fun k => if j = k then some c else s k

/-- Only successful installations recurse. Both attempts belong to the
same dispatch. The terminal row charges the private work without a store. -/
def serve (m : Modes) : Slots → List Grant → Log
  | s, [] => ⟨s,none,[]⟩
  | s, (j,x) :: rest =>
    let a := attempt (m j) (s j) x
    match a.install with
    | none => ⟨s,some j,[(j,a)]⟩
    | some c =>
      let r := serve m (replace s j c) rest
      { r with events := (j,a) :: r.events }

def dispatch (m : Modes) (p : Prepared) := serve m (fun _ => none) (weave p.left p.right)

def replayPair (old : Scores) (q : Request) : Scores × Option Log :=
  match preparePair q with
  | none => (old,none)
  | some p =>
    let r := dispatch (learned old) p
    (if r.failed.isSome then old else p.candidate, some r)

/-- A grant pays dispatch even if it fails. Both slots are initialized at
entry. Count switches from the initial A preference. -/
def changes (prev : Bool) : List (Bool × Mark) → Nat
  | [] => 0
  | (j,_) :: xs => (if j = prev then 0 else 1) + changes j xs

def units (t : Tariff) (switch : Nat) (q : Request) (m : Modes) (r : Log) :=
  2 * t.base.source + (t.base.frame + t.shape) * (q.left.frames.length + q.right.frames.length) +
    switch * changes false r.trace +
    total t.base.rates (m false) (r.job false) + total t.base.rates (m true) (r.job true)

def overhead (t : Tariff) (r : Log) :=
  t.selectPair + t.trainPair + (if r.failed.isSome then 0 else t.publishPair)

end Recompile.RV64.Predicate.CountReplay.Learning.Interleave
