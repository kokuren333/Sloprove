import AxiomVM.SessionEntry

namespace SessionRV64Boundary

/-- LP64 small allocation precondition and the rounded header size. -/
def smallValid (n : Nat) : Prop := 0 < n ∧ n ≤ 1024 ∧ n % 8 = 0

theorem smallRound (n : Nat) (lo : 0 < n) (hi : n ≤ 1024) :
    smallValid ((n + 7) / 8 * 8) ∧ n ≤ (n + 7) / 8 * 8 ∧
    (n + 7) / 8 * 8 < n + 8 := by
  unfold smallValid
  omega

example : ¬ smallValid 0 ∧ ¬ smallValid 9 ∧ ¬ smallValid 1032 ∧
    smallValid 8 ∧ smallValid 1024 := by
  unfold smallValid
  decide

/-- One unsigned increment per successful core call, including wrap. -/
theorem smallCharge (x n : Nat) :
    ((x + n) % 2^64 + 1) % 2^64 = (x + (n + 1)) % 2^64 := by
  omega

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- A setter consumes the low limb. Extra high limbs disappear even
    when the next allocation wraps the counter. -/
theorem heartbeatLow (hi lo delta : Nat) (h : lo < 2^64) :
    (hi * 2^64 + lo) % 2^64 = lo ∧
    ((hi * 2^64 + lo) % 2^64 + delta) % 2^64 = (lo + delta) % 2^64 := by
  have e : (hi * 2^64 + lo) % 2^64 = lo := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact ⟨e, by rw [e]⟩

/-- Reading the counter snapshots it before charging for a boxed result. -/
def readHeartbeat (n : Nat) : Nat × Nat :=
  (n, if n < 2^63 then n else (n + 1) % 2^64)

example : readHeartbeat (2^63 - 1) = (2^63 - 1, 2^63 - 1) ∧
    readHeartbeat (2^63) = (2^63, 2^63 + 1) ∧
    readHeartbeat (2^64 - 1) = (2^64 - 1, 0) := by decide

end SessionRV64Boundary
