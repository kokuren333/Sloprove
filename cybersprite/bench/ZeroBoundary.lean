/- Independent two-write fixtures. Memory starts at zero. The first fill
   writes 5, the proposed final fill writes 0. Observe traps and all bytes. -/
namespace Cybersprite.ZeroBoundary

abbrev Memory := Nat → UInt8

inductive Result where
  | done (bytes : Memory)
  | trap (bytes : Memory)

def fill (limit start len : Nat) (value : UInt8) : Result → Result
  | .trap m => .trap m
  | .done m =>
    if start + len ≤ limit then
      .done (fun i => if start ≤ i ∧ i < start + len then value else m i)
    else .trap m

/- The offset still matters when no byte is touched. -/
theorem empty_fill (limit start : Nat) (m : Memory) :
    fill limit start 0 0 (.done m) =
      if start ≤ limit then .done m else .trap m := by
  simp [fill, show ∀ i, ¬(start ≤ i ∧ i < start) by intros; omega]

structure Row where
  a : Nat  -- prior offset
  b : Nat  -- prior length
  c : Nat  -- candidate offset
  d : Nat  -- candidate length
  fresh : Bool
  indexed : Bool

def prior (limit : Nat) (r : Row) :=
  fill limit r.a r.b 5 (.done fun _ => 0)

def eligible (limit : Nat) (r : Row) : Bool :=
  r.fresh && !r.indexed && decide
    (r.a + r.b ≤ limit ∧ r.c + r.d ≤ limit ∧
      (r.b = 0 ∨ r.d = 0 ∨ r.a + r.b ≤ r.c ∨ r.c + r.d ≤ r.a))

/- Equal traps are insufficient. Require successful initialization as well
   as the two evidence flags, independently of byte equality. -/
theorem eligible_iff (limit : Nat) (r : Row) :
    eligible limit r = true ↔
    r.fresh = true ∧ r.indexed = false ∧
    ∃ m, prior limit r = .done m ∧ fill limit r.c r.d 0 (.done m) = .done m := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    prior, fill]
  constructor
  · rintro ⟨⟨hf, hi⟩, hp, hc, sep⟩
    simp only [ite_eq_left hp, ite_eq_left hc]
    refine ⟨hf, hi, _, rfl, congrArg Result.done ?_⟩
    funext i
    split
    · split
      · omega
      · rfl
    · rfl
  · rintro ⟨hf, hi, m, hp, hc⟩
    split at hp
    · cases hp
      split at hc
      · refine ⟨⟨hf, hi⟩, by assumption, by assumption, ?_⟩
        apply Decidable.byContradiction
        intro h
        have hit := congrFun (Result.done.inj hc) (max r.a r.c)
        rw [ite_eq_left (by omega), ite_eq_left (by omega)] at hit
        contradiction
      · contradiction
    · contradiction

def rows : List Row := [
  ⟨0, 4, 16, 0, true, false⟩,
  ⟨0, 4, 17, 0, true, false⟩,
  ⟨17, 0, 4, 2, true, false⟩,
  ⟨4, 4, 5, 0, true, false⟩,
  ⟨4, 4, 7, 1, true, false⟩,
  ⟨5, 0, 4, 4, true, false⟩,
  ⟨16, 0, 16, 0, true, false⟩,
  ⟨0, 4, 16, 1, true, false⟩,
  ⟨0, 4, 16, 0, false, false⟩,
  ⟨0, 4, 16, 0, true, true⟩]

theorem decisions : rows.map (eligible 16) =
    [true, false, false, true, false, true, true, false, false, false] := by decide

end Cybersprite.ZeroBoundary

open Cybersprite.ZeroBoundary

-- Bind the exported eight-field rows to the independently checked answer key.
def main (args : List String) : IO UInt32 := do
  let key := String.join (rows.map fun r => if eligible 16 r then "1" else "0")
  unless args == [key] do return 2
  for r in rows do
    IO.println s!"{r.a} {r.b} {r.c} {r.d} 1 {r.fresh.toNat} 1 {r.indexed.toNat}"
  return 0
