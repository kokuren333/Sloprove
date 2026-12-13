namespace RestrictedIntBudget

def fits (x : Int) : Prop := -(2^100 : Int) < x ∧ x < 2^100

theorem wide (x y : Int) (hx : fits x) (hy : fits y) :
    -(2^127 : Int) ≤ x + y ∧ x + y < 2^127 := by
  unfold fits at *
  omega

def advance (used : Nat) (big : Bool) : Option Nat :=
  if big then if used ≤ 65536 - 32 then some (used + 32) else none
  else some used

def bill (b : Bool) : Nat := if b then 32 else 0
def execute : List Bool → Nat → Option Nat
  | [], u => some u
  | b::bs, u => (advance u b).bind (execute bs)

theorem exactBudget (bs : List Bool) (u : Nat) (h : u ≤ 65536) :
    execute bs u =
      if u + (bs.map bill).sum ≤ 65536 then some (u + (bs.map bill).sum)
      else none := by
  induction bs generalizing u with
  | nil => simp [execute, h]
  | cons b bs ih =>
    cases b
    · simpa [execute, advance, bill] using ih u h
    · by_cases k : u ≤ 65536 - 32
      · simp [execute, advance, k, ih (u+32) (by omega), bill, Nat.add_assoc]
      · simp [execute, advance, k, bill, show ¬ u + (32 + (bs.map bill).sum) ≤ 65536 by omega]

#print axioms exactBudget
#print axioms wide

def needsBlock (v : Int) : Bool :=
  decide (v < -(2^31 : Int) ∨ (2^31 : Int) ≤ v)

def checked : List Int → Nat → Option Nat
  | [], u => some u
  | v::vs, u =>
    if -(2^100 : Int) < v ∧ v < 2^100 then
      (advance u (needsBlock v)).bind (checked vs)
    else none

theorem valueBudget (vs : List Int) (u : Nat) (h : u ≤ 65536) :
    checked vs u =
      if (∀ v ∈ vs, -(2^100 : Int) < v ∧ v < 2^100) then
        (if u + ((vs.map needsBlock).map bill).sum ≤ 65536 then
          some (u + ((vs.map needsBlock).map bill).sum) else none)
      else none := by
  rw [← exactBudget _ _ h]
  clear h
  induction vs generalizing u with
  | nil => simp [checked, execute]
  | cons v vs ih =>
    simp only [checked, List.forall_mem_cons, List.map_cons, execute]
    by_cases hv : -(2^100 : Int) < v ∧ v < 2^100
    · simp only [hv, ite_true, true_and]
      cases advance u (needsBlock v) with
      | none => simp
      | some w => simpa using ih w
    · simp only [hv, false_and, ite_false]

#print axioms valueBudget
end RestrictedIntBudget
