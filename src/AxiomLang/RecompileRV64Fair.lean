import AxiomLang.RecompileRV64Resume
import AxiomLang.RecompileRV64Rolling

/-! FAIR 2 over two immutable streams. False selects A. Only the first
sixteen windows of each stream can be released, in order, one at a time. -/

open Recompile.RV64.Adaptive.Rolling

namespace Recompile.RV64.Adaptive.Schedule.Resume.Fair

structure Entry where
  window : Window
  authorized : valid window.last = true
  bounded : fits window.last = true

def acceptWindow (w : Window) : Option Entry :=
  if h : valid w.last = true ∧ fits w.last = true then some ⟨w,h.1,h.2⟩ else none

abbrev Table := Bool → Nat → Entry

inductive Quantum where
  | one | two | four | fair
deriving DecidableEq, Repr

def grant (q : Quantum) (depth : Nat) : Nat :=
  match q with
  | .one => 1
  | .two => 2
  | .four => 4
  | .fair => if depth = 0 then 4 else if depth = 1 then 1 else 2

structure Line where
  cursor : Nat := 0
  released : Nat := 0
  cache : Option Cache := none

def Line.depth (l : Line) := l.released - l.cursor

structure Dispatch where
  job : Bool := false
  left : Nat := 0
  waited : Nat := 0
deriving DecidableEq, Repr

structure System where
  a : Line := {}
  b : Line := {}
  active : Dispatch := {}

def System.line (s : System) (t : Bool) := if t then s.b else s.a

def System.put (s : System) (t : Bool) (l : Line) :=
  if t then { s with b := l } else { s with a := l }

def System.drained (s : System) := s.a.depth == 0 && s.b.depth == 0

def release (s : System) (t : Bool) :=
  let l := s.line t
  if l.released < 16 then s.put t { l with released := l.released + 1 } else s

def pick (s : System) :=
  if (s.line s.active.job).depth = 0 then !s.active.job else s.active.job

structure Plan where
  tag : Nat
  waited : Nat
  next : Dispatch

/-- A zero tag continues the existing dispatch. Test exhaustion of the
selected queue at the next poll, after boundary releases have arrived. -/
def plan (q : Quantum) (d : Dispatch) (t : Bool) (depth : Nat) : Plan :=
  let fresh := d.left = 0 ∨ d.job ≠ t
  let n := grant q depth
  let left := (if fresh then n else d.left) - 1
  let wait := if depth = 0 then 0 else (if fresh then 0 else d.waited) + 1
  let next := if left = 0 ∨ wait = 2 then ⟨!t,0,0⟩ else Dispatch.mk t left wait
  ⟨if fresh then n else 0, wait, next⟩

structure Publication where
  job : Bool
  ordinal : Nat
  tag : Nat
  contested : Bool
  waited : Nat
  result : Outcome

def serveWindow (bank : Table) (q : Quantum) (s : System) (t : Bool) :
    System × Publication :=
  let l := s.line t
  let depth := (s.line (!t)).depth
  let p := plan q s.active t depth
  let o := execute .rolling l.cache (bank t l.cursor).window
  let updated := s.put t { l with cursor := l.cursor + 1, cache := o.next }
  ({ updated with active := p.next }, ⟨t,l.cursor,p.tag,decide (0 < depth),p.waited,o⟩)

inductive Action where
  | arrive (job : Bool)
  | pause
  | poll

/-- One poll reserves a whole window including one possible private retry.
No credit is carried by a pause. Keep the unspent dispatch and its wait. -/
def tick (bank : Table) (q : Quantum) (s : System) : Action → System × Option Publication
  | .arrive t => (release s t, none)
  | .pause => (s, none)
  | .poll =>
    let t := pick s
    if (s.line t).depth = 0 then (s, none)
    else
      let r := serveWindow bank q s t
      (r.1, some r.2)

def run (bank : Table) (q : Quantum) : System → List Action → System × List Publication
  | s, [] => (s, [])
  | s, c :: cs =>
    let r := tick bank q s c
    let tail := run bank q r.1 cs
    (tail.1, r.2.toList ++ tail.2)

end Recompile.RV64.Adaptive.Schedule.Resume.Fair
