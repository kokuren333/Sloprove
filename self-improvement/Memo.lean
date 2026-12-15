import Stream

open Recompile.RV64

namespace Alerts.Memo

/-- One volatile entry for the fixed predicate. Reset and veto drop it. -/
abbrev Entry := Option (Reg × Reg)

def lookup (cache : Entry) (x : Reg) : Option Reg :=
  match cache with
  | none => none
  | some (key, b) => if key = x then some b else none

def expected (x : Reg) : Reg := if x.toInt < 7 then 1 else 0

def Valid (cache : Entry) : Prop :=
  ∀ x b, lookup cache x = some b → b = expected x

def choose (cache : Entry) (x t : Reg) : Option Reg :=
  match lookup cache x with
  | some b => some b
  | none => do
    let (b, _, 0) ← exec (emit cutoff .single) (cost .single) x t | none
    return b

/-- Return private count, final entry and hit positions (first item at bit zero).
Both hits and newly executed results face the same check before use. -/
def scan (scratch : Nat → Reg) : Nat → Entry → List Reg → Option (Nat × Entry × Nat)
  | _, cache, [] => some (0, cache, 0)
  | i, cache, x :: xs => do
    let b ← choose cache x (scratch i)
    guard (b = expected x)
    let (n, last, mask) ← scan scratch (i+1) (some (x, b)) xs
    return (b.toNat + n, last, (lookup cache x).isSome.toNat + 2 * mask)

def reference : Plan := ⟨[.pair], by decide, by decide⟩

/-- On veto, independently check the single delivered reference retry.
Return total, whether to publish once, and the invalidated entry. -/
def recover (prior : Nat) (xs : List Reg) (retry : Option Nat) : Nat × Bool × Entry :=
  if retry = some (count xs) then (prior + count xs, true, none)
  else (prior, false, none)

end Alerts.Memo
