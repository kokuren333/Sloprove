import AxiomVM.SessionEntry

/- Regression oracles for a 64-bit runtime port. No foreign code is trusted here. -/
namespace SessionRV64Boundary
open AxiomLang AxiomVM AxiomVM.Kernel

/-- Multiply one unsigned limb, accumulate a digit and an incoming carry. -/
theorem mulCarry (a b d c : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (hd : d < 2^64) (hc : c < 2^64) :
    a*b+d+c < 2^128 ∧ (a*b+d+c)/2^64 < 2^64 := by
  have h := Nat.mul_le_mul (show a ≤ 18446744073709551615 by omega)
    (show b ≤ 18446744073709551615 by omega)
  omega

theorem parityLow (e : Nat) : (e % 2^64) % 2 = e % 2 := by
  omega

private def deep : Nat → Raw
  | 0 => .litInt 0
  | k+1 => .add (.litInt 0) (deep k)

private def trace (r : Raw) (b : Nat) : Option (Nat × Nat × List (Nat × Trap)) :=
  (sessionRunRaw 1 25 b r).map fun (s,u) => (u,s.ready.length,s.trapped)

set_option maxRecDepth 4096 in
example : trace (deep 9) 9 = some (9,1,[]) := by decide

set_option maxRecDepth 4096 in
example : trace (deep 9) 10 = some (10,0,[(1,.stackOverflow)]) := by decide

example : trace (deep 10) 10 = none := by decide

/-- Narrowing a literal before weighing it would change admission. -/
example : trace (.litInt (2^64 + 19)) 0 = none ∧
    trace (.litInt 19) 0 = some (0,1,[]) := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary
open AxiomLang AxiomVM AxiomVM.Kernel

/-- Check both comparisons against the head and comparisons within the tail. -/
private def withPids (ids : List Nat) : KernelState :=
  let st := artifactState []
  { st with ready := ids.flatMap fun id => st.ready.map fun p => { p with pid := id } }

example : restoreCheck bootCfg (withPids [1,2,3]) = true := by decide
example : restoreCheck bootCfg (withPids [1,2,1]) = false := by decide
example : restoreCheck bootCfg (withPids [1,2,2]) = false := by decide

/-- A distinct ready list can still conflict with the trapped list. -/
example : restoreCheck bootCfg
    { withPids [1,2] with trapped := [(2, .stackOverflow)] } = false := by decide

/-- The extra restore check spans both terminal lists. -/
example : let st := { withPids [1] with finished := [(2, [])], trapped := [(2, .stackOverflow)] }
          checkBoot st = true ∧ restoreCheck bootCfg st = false := by decide

-- Return-value model only. No foreign symbol or runtime hook is installed.
private def loopPow (a : Int) : Nat → Int → Int
  | 0, r => r
  | n+1, r => loopPow a n (r * a)

private theorem loop_ok (a : Int) (n : Nat) (r : Int) :
    loopPow a n r = r * a ^ n := by
  induction n generalizing r with
  | zero => simp [loopPow]
  | succ n ih => rw [loopPow, ih, Int.mul_assoc, Int.pow_succ']

private def replacement (a : @& Int) (n : @& Nat) := loopPow a n 1

theorem replacement_correct (a : Int) (n : Nat) :
    replacement a n = a ^ n := by
  simp [replacement, loop_ok]

#print axioms replacement_correct

-- The signed wire interval includes the lower endpoint only.
theorem signedPack (i : Int) :
    packValue (.int i) =
      if -(replacement 2 63) ≤ i ∧ i < replacement 2 63 then
        some (.int64 i) else none := by
  simp only [replacement_correct, packValue]

-- Independent pure calls, with the same quantum, tick count and fuel.
private def runAdd (a : Int) (b : Raw) :=
  (sessionRunRaw 8 8 64 (.add (.litInt a) b)).map fun (s, used) =>
    (used, s.ready.isEmpty, s.trapped.isEmpty, match s.finished with
      | [(1, [.int i])] => some i
      | _ => none)

example : runAdd 8 (.litBool true) = none := by decide
example : runAdd 8 (.litInt 9) = some (3, true, true, some 17) := by decide
example : runAdd 9 (.litInt 9) = none := by decide
example : runAdd 4 (.litInt 5) = some (3, true, true, some 9) := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- The 19-digit magnitude fits, but its prefixed decimal may exceed UInt64. -/
theorem signedOffset (x : Int) (lo : -(2^63) ≤ x) (hi : x < 2^63) :
    let m := (x.natAbs : Int)
    let b := (10: Int)^19
    m < b ∧ 2^63 ≤ b ∧ b + m < 2*b ∧
    (if x < 0 then b - (b + m) else (b + m) - b) = x := by
  dsimp
  split <;> omega

example : (10:Nat)^19 + 2^63 > 2^64 ∧
    trace (.litInt (-(2^63))) 0 = none ∧
    trace (.litInt (2^63-1)) 0 = none := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- Arithmetic obligations when Nat operations borrow their operands as Int. -/
theorem natViaSigned (a b : Nat) :
    ((a : Int) + (b : Int)).toNat = a + b ∧
    (if a ≤ b then 0 else ((a : Int) - (b : Int)).toNat) = a - b ∧
    (b < a → 0 < (a : Int) - (b : Int)) := by
  split <;> omega

example : (2^63 : Nat) - (2^31 + 1) = 9223372034707292159 ∧
    (2^63 : Nat) - (2^63 + 1) = 0 ∧
    (2^63 : Nat) + (2^63 - 1) = 18446744073709551615 := by decide

example : trace (.litInt (Int.ofNat ((2^128 : Nat) + 19 - 2^64))) 0 = none ∧
    trace (.litInt (Int.ofNat ((2^128 : Nat) + 19 - 2^128))) 0 =
      some (0,1,[]) := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

theorem subLimbBorrow (x y b : Int) (hx : 0 ≤ x ∧ x < 2^64)
    (hy : 0 ≤ y ∧ y < 2^64) (hb : b = 0 ∨ b = 1) :
    let k : Int := if x < y + b then 1 else 0
    let r := x - y - b + 18446744073709551616 * k
    (0 ≤ r ∧ r < 2^64) ∧
      r - 18446744073709551616 * k = x - y - b := by
  dsimp
  split <;> omega

example : (2^192 : Int) - (2^128 + 1) = (2^64 - 2) * 2^128 + (2^128 - 1) ∧
    (-(2^128) : Int) - (-(2^128) + 2147483648) = -2147483648 ∧
    (2^128 : Int) - (2^128 - 2147483648) = 2147483648 := by decide

example : trace (.litInt ((2^192 : Int) - (2^192 - 19))) 0 = some (0,1,[]) ∧
    trace (.litInt ((2^192 : Int) - (2^192 - 20))) 0 = none := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

theorem addByBorrowedSub (a b : Int) :
    a - (-b) = a + b ∧ b - (-a) = a + b := by omega

example : (2147483648 : Int) - (-(-2147483648)) = 0 ∧
    (-2147483649 : Int) - (-2147483648) = -1 := by decide

example : trace (.litInt ((2^128 : Int) - (-19))) 0 = none ∧
    trace (.litInt ((2^128 : Int) - (2^128 - 19))) 0 =
      some (0,1,[]) := by decide

/-- One base-2^32 step when extracting nine decimal digits. -/
theorem mulDecimalStep (r w : Nat) (hr : r < 1000000000) (hw : w < 2^32) :
    let t := r * 2^32 + w
    t < 2^62 ∧ t / 1000000000 < 2^32 ∧ t % 1000000000 < 1000000000 ∧
      t = (t / 1000000000) * 1000000000 + t % 1000000000 := by
  dsimp
  omega

theorem mulBufferBound (x y : Nat) (hx : x < 2^128) (hy : y < 2^128) :
    x*y < 10^78 := by
  have h := Nat.mul_le_mul (show x ≤ 2^128 by omega) (show y ≤ 2^128 by omega)
  omega

example : trace (.mul (.litInt (2^63 - 1)) (.litInt (2^64 - 2))) 32 = none ∧
    trace (.mul (.litInt 2) (.litInt 3)) 2 = some (2,1,[]) ∧
    trace (.mul (.litInt 2) (.litInt 3)) 3 = some (3,0,[]) := by decide

#print axioms mulDecimalStep
#print axioms mulBufferBound

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- Reading a magnitude bit with the negated signed multiplicand cached. -/
theorem mulPrefix (x p r : Int) (hr : r = x * p) :
    r + r = x * (p + p) ∧
    (r + r) - (-x) = x * (p + p + 1) := by
  rw [hr, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
  omega

theorem mulNegativePrefix (x p : Int) :
    (-x) * p = x * (-p) := by rw [Int.neg_mul, Int.mul_neg]

example : (-1 : Int) * 2147483648 = -2147483648 ∧
    (-1 : Int) * (-2147483648) = 2147483648 ∧
    ((2^64 + 1 : Int) * (1 - 2^64)) = 1 - 2^128 := by decide

example : trace (.litInt ((2^64 + 19 : Int) * 1)) 0 = none ∧
    trace (.litInt ((2^64 + 19 : Int) * 0)) 0 = some (0,1,[]) := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- A limb multiply with an existing digit and incoming carry fits UInt128. -/
theorem rowMulBound (a b d c : Nat)
    (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64) (hc : c < 2^64) :
    a*b + d + c < 2^128 ∧ (a*b + d + c) / 2^64 < 2^64 := by
  have h := Nat.mul_le_mul (show a ≤ 2^64 - 1 by omega)
    (show b ≤ 2^64 - 1 by omega)
  omega

theorem rowMulSplit (t : Nat) : t % 2^64 + 2^64 * (t / 2^64) = t :=
  Nat.mod_add_div t _

example : ((2^128 - 1 : Int) * (2^128 + 1)) = 2^256 - 1 ∧
    (-(2^128 : Int)) * (2^128 + 1) = -(2^256 + 2^128) := by decide

example : trace (.litInt ((2^128 - 1 : Int) * (2^128 + 1) - (2^256 - 20))) 0 =
    some (0,1,[]) ∧
    trace (.litInt ((2^128 - 1 : Int) * (2^128 + 1) - (2^256 - 21))) 0 =
    none := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary
-- Multiplication by zero must not erase an invalid operand before admission.
example : trace (.mul (.litInt 0) (.litInt 0)) 3 = some (3,0,[]) ∧
    trace (.mul (.litInt (2^128)) (.litInt 0)) 3 = none ∧
    trace (.mul (.litInt 0) (.litInt (-(2^192)))) 3 = none ∧
    trace (.mul (.litInt 0) (.litBool true)) 3 = none := by decide
end SessionRV64Boundary

namespace SessionRV64Boundary

/-- First-fit scan ending at stop, in units of 16 bytes. -/
theorem rvBlockExtent (n stop : Nat) (h : 8 ≤ n) (cap : stop ≤ 65536)
    (room : (n + 15) / 16 ≤ stop) :
    let start := stop - (n + 15) / 16
    start < stop ∧ start * 16 + n ≤ stop * 16 ∧ stop * 16 ≤ 1048576 ∧
    stop * 16 < start * 16 + n + 16 := by
  dsimp
  omega

theorem rvLimbExtent (n i : Nat) (h : n ≤ 2147483647) (hi : i < n) :
    24 + i * 8 + 8 ≤ 24 + n * 8 ∧ 24 + n * 8 < 2^64 := by
  omega

example : 24 + 131069 * 8 = 1048576 ∧ 1048576 < 24 + 131070 * 8 := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- In the negative shared range, only the last atomic drop reaches zero. -/
theorem rvSharedDrop (rc : Int) (active : -1610612736 < rc) (mt : rc < 0) :
    -1610612736 < rc + 1 ∧ rc + 1 ≤ 0 ∧ (rc + 1 = 0 ↔ rc = -1) := by
  omega

/-- The intrusive deletion list splits a checked address across two fields. -/
theorem rvDeleteLink (p : Nat) (h : p < 2^48) :
    (p / 2^32) % 2^16 * 2^32 + p % 2^32 = p := by
  omega

example : (2^48 : Nat) / 2^32 % 2^16 = 0 := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- A batch of shared releases, with one reference held by a promise.
    The final transition cannot precede release of the promise's edge. -/
theorem rvPromiseEdge (n k : Nat) (h : k ≤ n) (active : n + 1 < 1610612736) :
    (let rc : Int := -((n : Int) + 1) + k;
    -1610612736 < rc ∧ rc < 0 ∧ (rc + 1 = 0 ↔ k = n)) := by
  dsimp
  omega

/-- Only one release in the sequence can take the last reference. -/
theorem rvUniqueLastRelease (rc i j : Int)
    (a : rc + i + 1 = 0) (b : rc + j + 1 = 0) : i = j := by
  omega

end SessionRV64Boundary

namespace SessionRV64Boundary


/-- With one exclusive reservation per slot, posting and consuming a
    job conserves capacity and cannot underflow the reserved count. -/
theorem rvSlotTransfer (idle reserved posted : Nat)
    (total : idle + reserved + posted = 8) (claim : 0 < idle) :
    let next := (idle - 1, reserved + 1, posted)
    next.1 + next.2.1 + next.2.2 = 8 ∧
    next.2.1 > 0 ∧
    next.1 + (next.2.1 - 1) + (next.2.2 + 1) = 8 ∧
    next.1 + 1 = idle := by
  dsimp
  omega

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- LP64 Array.push. The guarded growth leaves room for the appended
    element and the 24-byte header, including on a shared copy. -/
theorem rvPushExtent (n cap : Nat) (valid : n ≤ cap)
    (fits : 24 + 8 * cap < 2^64)
    (guard : cap - n ≤ n → cap < 1152921504606846974) :
    let next := if cap - n ≤ n then 2 * (cap + 1) else cap
    n + 1 ≤ next ∧ 24 + 8 * next < 2^64 := by
  dsimp
  split <;> omega

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- One binary long division step. Only one subtraction is necessary. -/
theorem rvDivPrefix (p q d r bit : Nat) (inv : p = q*d + r)
    (rem : r < d) (digit : bit ≤ 1) :
    let t := 2*r + bit
    let q' := if t ≥ d then 2*q+1 else 2*q
    let r' := if t ≥ d then t-d else t
    2*p+bit = q'*d + r' ∧ r' < d := by
  dsimp
  split
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  · rw [Nat.mul_assoc]
    omega

/-- A magnitude can be recovered from its USize projection and high part. -/
theorem rvWordProjection (lo hi : Nat) (h : lo < 2^64) :
    (lo + 2^64*hi) % 2^64 = lo ∧ (lo + 2^64*hi) / 2^64 = hi := by
  omega

end SessionRV64Boundary

namespace SessionRV64Boundary

theorem rvArrayFill {α : Type} (xs : List α) (a : Array α) :
    (xs.toArrayAux a).toList = a.toList ++ xs := by
  induction xs generalizing a with
  | nil => simp [List.toArrayAux]
  | cons x xs ih => rw [List.toArrayAux, ih]; simp

theorem rvUtf8Extent (used width : Nat) (w : 1 ≤ width ∧ width ≤ 4)
    (fits : used ≤ 2^64 - 34 - width) :
    used < used + width ∧ 32 + (used + width + 1) < 2^64 := by
  omega

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- Atomic owner word after a release request. Zero denotes unlocked. -/
def rvReleaseOwner (owner caller : Nat) : Nat :=
  if owner = caller then 0 else owner

theorem rvForeignReleasePreservesOwner (owner caller : Nat) (h : owner ≠ caller) :
    rvReleaseOwner owner caller = owner := by
  simp [rvReleaseOwner, h]

/-- Two serialized acquire attempts without an intervening release. -/
theorem rvSecondAcquireBlocked (owner first : Nat) (h : first ≠ 0) :
    (if owner = 0 then first else owner) ≠ 0 := by
  split <;> omega

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- Successful registration in a serialized TLS table preserves uniqueness.
    Zero represents a vacant slot. -/
theorem rvBindUnique (old : Fin 9 → Nat) (slot : Fin 9) (id : Nat)
    (unique : ∀ i j, old i ≠ 0 → old i = old j → i = j)
    (fresh : ∀ i, old i ≠ id) :
    let next := fun i => if i = slot then id else old i
    ∀ i j, next i ≠ 0 → next i = next j → i = j := by
  intro next i j live eq
  by_cases hi : i = slot <;> by_cases hj : j = slot
  · exact hi.trans hj.symm
  · exact False.elim (fresh j (by simpa [next, hi, hj] using eq.symm))
  · exact False.elim (fresh i (by simpa [next, hi, hj] using eq))
  · exact unique i j (by simpa [next, hi] using live) (by simpa [next, hi, hj] using eq)

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- A prefix of a UART line, including malformed sequences replaced by U+FFFD.
    Each step consumes at least one input byte and emits at most four bytes. -/
theorem rvLineStep (used consumed remaining step width : Nat)
    (inv : used ≤ 4 * consumed) (limit : consumed + remaining ≤ 4096)
    (take : step ≤ remaining) (progress : 0 < step) (bound : width ≤ 4) :
    used + width ≤ 4 * (consumed + step) ∧
    consumed + step + (remaining - step) ≤ 4096 ∧
    used + width + 1 ≤ 16385 ∧ remaining - step < remaining := by
  omega

/-- Without input progress, even a one-byte output can break the bound. -/
theorem rvLineNoProgress : ¬ (16384 + 1 + 1 ≤ (16385 : Nat)) := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- One serialized owner release per step. The callback fires only on 1 → 0. -/
private def rvLeafDrops : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | n+1, k+1 => (if n = 0 then 1 else 0) + rvLeafDrops n k

theorem rvLeafOnce (owners steps : Nat) :
    rvLeafDrops owners steps = if 0 < owners ∧ owners ≤ steps then 1 else 0 := by
  induction owners generalizing steps with
  | zero => simp [rvLeafDrops]
  | succ n ih =>
    cases steps with
    | zero => simp [rvLeafDrops]
    | succ k =>
      rw [rvLeafDrops, ih]
      cases n <;> simp

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- Normal binary32 to binary64, keeping the sign. The rebias preserves
the signed exponent and the scaled significands represent equal fractions. -/
theorem rvNormalWiden (e f : Nat) (he : 0 < e) (hu : e < 255) (hf : f < 2^23) :
    0 < e + 896 ∧ e + 896 < 2047 ∧
    (e : Int) - 127 = ((e + 896 : Nat) : Int) - 1023 ∧
    f * 2^29 < 2^52 ∧
    (2^23 + f) * 2^52 = (2^52 + f * 2^29) * 2^23 := by
  omega

/-- Raw zero-extension of the binary32 exponent changes the value. -/
theorem rvUnbiasedCounterexample :
    (159 : Int) - 127 = 32 ∧ (159 : Int) - 1023 ≠ 32 := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- The six class identity checks at loop handoff give injective dispatch. -/
theorem rvUvDistinct (a b c d : Nat) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Function.Injective (fun i : Fin 4 =>
      if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d) := by
  intro i j h
  apply Fin.ext
  dsimp only at h
  all_goals repeat' split at h
  all_goals omega

/-- Adjacent pairs alone miss a timer/UDP collision. -/
theorem rvUvAdjacentMiss :
    (1 : Nat) ≠ 2 ∧ (2 : Nat) ≠ 1 ∧ (1 : Nat) ≠ 3 ∧ (1 : Nat) = 1 := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- Sequential model of a successful owner CAS followed by a competing CAS.
A failed acquire leaves the token unchanged, as does a foreign release. -/
theorem rvLoopExclusive (a b : Nat) (ha : a ≠ 0) (hb : b ≠ a) :
    let cas := fun (owner expected next : Nat) => if owner = expected then next else owner
    let held := cas 0 0 a
    cas held 0 b = a ∧ cas held b 0 = a ∧ cas held a 0 = 0 := by
  simp [ha, Ne.symm hb]

/-- Reusing a TLS token lets a different caller release the lock. -/
theorem rvLoopAlias (a b : Nat) (same : a = b) :
    (if a = b then 0 else a) = 0 := by simp [same]

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- A serialized cold call rechecks publication after taking the lock. -/
private def publishOnce (slot : Option Nat) (fresh : Nat) : Option Nat :=
  match slot with
  | none => some fresh
  | some n => some n

theorem publishedStable (slot : Option Nat) (first later : Nat) :
    publishOnce (publishOnce slot first) later = publishOnce slot first := by
  cases slot <;> rfl

example : ((2^192 - 1 : Int) * (2^192 + 1)) = (2^192 * 2^192) - 1 ∧
    (-(2^192 : Int)) * (2^192 + 1) = -((2^192 * 2^192) + 2^192) := by decide

example : trace (.litInt ((2^192 - 1 : Int) * (2^192 + 1) - ((2^192 * 2^192) - 20))) 0 =
    some (0,1,[]) ∧
    trace (.litInt ((2^192 - 1 : Int) * (2^192 + 1) - ((2^192 * 2^192) - 21))) 0 =
    none := by decide

#print axioms publishedStable
#print axioms rowMulBound
#print axioms rowMulSplit

end SessionRV64Boundary

namespace SessionRV64Boundary

/-- Only successful module initialization reaches the end marker in entry. -/
private def afterInit (ended success : Bool) := ended || success

theorem initPhaseHistory (ended : Bool) (xs : List Bool) :
    xs.foldl afterInit ended = (ended || xs.any id) := by
  induction xs generalizing ended with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases ended <;> cases x <;> simp [afterInit]

example : [false, false].foldl afterInit false = false ∧
    [false, true, false, true].foldl afterInit false = true := by decide

#print axioms initPhaseHistory
end SessionRV64Boundary

namespace SessionRV64Boundary

/- Two callers saw an empty slot before either acquired the lock. Model the
   critical sections in acquisition order. Assume mutual exclusion, release
   visibility to the next owner, no reset, and distinct nonzero caller IDs.
   This is a serial trace model, not a proof of a target memory model. -/
private def finishCold (slot : Option Nat) (id : Nat) (ok recheck : Bool) :
    Option Nat :=
  if !ok then slot else if recheck then publishOnce slot id else some id

private def twoCold (ok₁ ok₂ recheck : Bool) : List (Option Nat) :=
  let first := finishCold none 1 ok₁ recheck
  [none, first, finishCold first 2 ok₂ recheck]

example : twoCold false false true = [none, none, none] ∧
    twoCold false true true = [none, none, some 2] ∧
    twoCold true false true = [none, some 1, some 1] ∧
    twoCold true true true = [none, some 1, some 1] := by decide

-- Negative control. A stale decision from before acquisition loses publication.
example : twoCold true true false = [none, some 1, some 2] ∧
    twoCold true true false ≠ twoCold true true true := by decide

theorem successfulRecheckStable (first later : Nat) (ok : Bool) :
    finishCold (finishCold none first true true) later ok true = some first := by
  cases ok <;> rfl

#print axioms successfulRecheckStable
end SessionRV64Boundary
