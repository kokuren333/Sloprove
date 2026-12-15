import Init

namespace HeartbeatReadTrace

-- LP64 snapshots. A split counter fails to see the allocation of a boxed Nat.
private def observed (joined : Bool) (k : Nat) : Nat × Nat :=
  (k, if joined && decide (2^63 ≤ k) then (k+1) % 2^64 else k)

-- After a matching read, the small allocation adds one and add(j) adds j.
-- Before the first mismatch, the three pre-read offsets are 0, 1, 3.
private def agrees (k : Nat) : Prop :=
  observed true k = observed false k

theorem agrees_iff (k : Nat) (hk : k < 2^64) : agrees k ↔ k < 2^63 := by
  simp [agrees, observed]
  omega

theorem firstAtThird (k : Nat) (hk : k + 3 < 2^64) :
    (agrees k ∧ agrees (k+1) ∧ ¬ agrees (k+3)) ↔
      2^63 - 3 ≤ k ∧ k ≤ 2^63 - 2 := by
  rw [agrees_iff k (by omega), agrees_iff (k+1) (by omega),
      agrees_iff (k+3) hk]
  omega

private def step (joined : Bool) (k j : Nat) :=
  ((observed joined k).2 + 1 + j) % 2^64

private def third (joined : Bool) :=
  observed joined (step joined (step joined 9223372036854775806 0) 1)

example : third true = (9223372036854775809, 9223372036854775810) ∧
    third false = (9223372036854775809, 9223372036854775809) := by decide

example : observed true (2^64-1) = (2^64-1, 0) ∧
    observed false (2^64-1) = (2^64-1, 2^64-1) := by decide

#print axioms agrees_iff
#print axioms firstAtThird
end HeartbeatReadTrace
