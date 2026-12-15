import Memo

open Recompile.RV64

namespace Alerts.Roll

abbrev Seed := Option (Nat × Nat)

def Valid (xs : List Reg) : Seed → Prop
  | none => True
  | some (q, n) => n = count (frame xs q)

def singles : Plan := ⟨[.single], by decide, by decide⟩

/-- Zero means rescan. A predicted stride never authorizes a read by itself. -/
def eligible (q p d : Nat) : Prop := (d = 1 ∨ d = 2) ∧ q + d = p

instance (q p d : Nat) : Decidable (eligible q p d) := by
  unfold eligible
  infer_instance

def compute (xs : List Reg) (scratch : Nat → Reg) (p d : Nat) (seed : Seed) :
    Option Nat :=
  let full := run singles scratch 0 (frame xs p)
  match seed with
  | none => full
  | some (q, n) =>
    if eligible q p d then do
      let gone ← run singles scratch 0 ((xs.drop q).take d)
      let fresh ← run singles scratch d ((xs.drop (q+8)).take d)
      return n - gone + fresh
    else full

/-- Clean sequence of (offset, predicted stride, reset) requests. -/
abbrev Request := Nat × Nat × Bool

def sweep (xs : List Reg) (scratch : Nat → Reg) : Seed → List Request → Option (List Nat)
  | _, [] => some []
  | seed, (p, d, reset) :: rest => do
    let n ← compute xs scratch p d (if reset then none else seed)
    let tail ← sweep xs scratch (some (p, n)) rest
    return n :: tail

structure Result where
  published : List Nat
  seed : Seed
  refused : Bool

/-- Each attempt is private. A veto may consume one full pair retry. -/
def finish (prior : List Nat) (xs : List Reg) (p : Nat)
    (candidate retry : Option Nat) : Result :=
  let expected := count (frame xs p)
  let accepted := if candidate = some expected then candidate else retry
  if accepted = some expected then
    let n := accepted.getD 0
    ⟨prior ++ [n], some (p, n), false⟩
  else ⟨prior, none, true⟩

end Alerts.Roll
