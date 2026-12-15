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

instance (raw slots : List Nat) : Decidable (Canonical raw slots) := by
  unfold Canonical
  infer_instance

/-- Read at most four symbols, then require exact reconstruction of the fixture. -/
def decodeSchedule : List Nat → Option (List Nat)
  | [] => none
  | n :: body =>
    let slots := body.take (min n 4)
    if Canonical (n :: body) slots then some slots else none

/-- Window zero rescans. The first transition starts at byte one. -/
def prediction (slots : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => slots[i % slots.length]?.getD 0

def requests (slots offsets : List Nat) (reset : Nat) : List Request :=
  offsets.mapIdx fun i p => (p, prediction slots i, i == reset)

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

/-- Record both sides of the private retry probe. Only the delivered
value of the original-pair retry may reach the publication check. -/
def resolve (prior : List Nat) (xs : List Reg) (scratch : Nat → Reg)
    (p n flips : Nat) : Nat × Option (Nat × Nat) × Result :=
  let first := if flips > 0 then n ^^^ 1 else n
  let retry := if first = count (frame xs p) then none else
    (run Memo.reference scratch 0 (frame xs p)).map fun r =>
      (r, if flips = 2 then r ^^^ 1 else r)
  (first, retry, finish prior xs p (some first) (retry.map Prod.snd))

structure Attempt where
  job : Request
  used : Nat
  computed : Nat
  first : Nat
  retry : Option (Nat × Nat)
  committed : Seed

structure Trace where
  attempts : List Attempt
  remaining : List Request
  state : Result

def stride (seed : Seed) (p d : Nat) : Nat :=
  match seed with
  | some (q, _) => if eligible q p d then d else 0
  | none => 0

/-- The fault index is relative to the unconsumed requests. Disarm it
after the targeted window. Refusal records that attempt and stops here. -/
def drive (xs : List Reg) (scratch : Nat → Reg) (prior : List Nat) (seed : Seed)
    (fault flips : Nat) : List Request → Option Trace
  | [] => some ⟨[], [], ⟨prior, seed, false⟩⟩
  | (p, d, clear) :: rest => do
    let ready := if clear then none else seed
    let n ← compute xs scratch p d ready
    let (first, retry, next) := resolve prior xs scratch p n (if fault = 0 then flips else 0)
    let event : Attempt := ⟨(p, d, clear), stride ready p d, n, first, retry, next.seed⟩
    if next.refused then
      return ⟨[event], rest, next⟩
    let tail ← drive xs scratch next.published next.seed (fault - 1)
      (if fault = 0 then 0 else flips) rest
    return {tail with attempts := event :: tail.attempts}

end Alerts.Roll
