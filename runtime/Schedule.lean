import AxiomProofs.RecompileRV64

/-! Per-job semantics for the two cooperative streams. Project a schedule
onto one job, keeping private vetoes (false) and publications (true).
Release times and dispatch boundaries may constrain this projection.
Only a complete execution returns some output. -/

namespace Schedule

abbrev Batch := List Int
abbrev Record := Nat × Int

def alerts (xs : Batch) : Int :=
  (xs.map fun x => if x ≤ 6 then (1 : Int) else 0).sum

def intent : List Batch → List Record
  | [] => []
  | x :: xs => (xs.length + 1, alerts x) :: intent xs

def mask : Recompile.Mask := ⟨7, rfl⟩

theorem batch_value (xs : Batch) :
    (xs.map mask.value).sum = alerts xs := by
  have eq : mask.value = fun x => if x ≤ 6 then 1 else 0 := by
    funext x
    rw [AxiomProofs.Recompile.Mask.value_eq]
    have h : x < mask.cut ↔ x ≤ 6 := by change x < 7 ↔ _; omega
    simp only [h]
  rw [eq]
  rfl

theorem alert_bounds (xs : Batch) : 0 ≤ alerts xs ∧ alerts xs ≤ xs.length := by
  induction xs with
  | nil => simp [alerts]
  | cons x xs ih =>
    simp only [alerts, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

-- Adjacent windows in one immutable stream share precisely this tail.
-- Bound the subtraction separately, before the unsigned guest addition.
def slide (previous outgoing incoming : Int) : Int :=
  previous - mask.value outgoing + mask.value incoming

theorem slide_exact (x y : Int) (shared : Batch) (width : shared.length = 7)
    (previous : Int) (valid : previous = alerts (x :: shared)) :
    let rest := previous - mask.value x
    let result := slide previous x y
    0 ≤ rest ∧ rest ≤ 7 ∧ 0 ≤ result ∧ result ≤ 8 ∧
      result = alerts (shared ++ [y]) := by
  have mid := alert_bounds shared
  have full := alert_bounds (shared ++ [y])
  have before : previous = mask.value x + alerts shared := by
    rw [valid, ← batch_value, ← batch_value, List.map_cons, List.sum_cons]
  have after : alerts (shared ++ [y]) = alerts shared + mask.value y := by
    rw [← batch_value, ← batch_value, List.map_append, List.sum_append]
    simp
  simp only [List.length_append, List.length_cons, List.length_nil] at full
  dsimp only [slide]
  omega

-- Two departures precede both arrivals. Bound every intermediate in
-- that order so unsigned subtraction never needs wraparound.
def slideTwo (previous x₀ x₁ y₀ y₁ : Int) : Int :=
  previous - mask.value x₀ - mask.value x₁ + mask.value y₀ + mask.value y₁

theorem slideTwo_exact (x₀ x₁ y₀ y₁ : Int) (shared : Batch)
    (width : shared.length = 6) (previous : Int)
    (valid : previous = alerts (x₀ :: x₁ :: shared)) :
    let first := previous - mask.value x₀
    let rest := first - mask.value x₁
    let partialCount := rest + mask.value y₀
    let result := slideTwo previous x₀ x₁ y₀ y₁
    0 ≤ first ∧ first ≤ 7 ∧ 0 ≤ rest ∧ rest ≤ 6 ∧
      0 ≤ partialCount ∧ partialCount ≤ 7 ∧ 0 ≤ result ∧ result ≤ 8 ∧
      result = alerts (shared ++ [y₀, y₁]) := by
  have first := alert_bounds (x₁ :: shared)
  have rest := alert_bounds shared
  have part := alert_bounds (shared ++ [y₀])
  have full := alert_bounds (shared ++ [y₀, y₁])
  dsimp only [slideTwo]
  simp only [← batch_value, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.length_append,
    List.length_cons, List.length_nil, width] at first rest part full valid ⊢
  omega

-- Model one checked attempt on a released window. Cursor counts public
-- records, so remaining credit is 16 - cursor. Position is a sample index.
structure Committed where
  cursor : Nat
  position : Nat
  count : Int

def attempt (s : Committed) (pos : Nat) (xs : Batch) (candidate : Int)
    (veto : Bool) : Committed :=
  if veto || candidate != alerts xs then s else ⟨s.cursor + 1, pos, candidate⟩

theorem rejected (s : Committed) (pos : Nat) (xs : Batch) (candidate : Int)
    (veto : Bool) (bad : veto = true ∨ candidate ≠ alerts xs) :
    attempt s pos xs candidate veto = s := by
  rcases bad with h | h <;> simp [attempt, h]

theorem retry_once (s : Committed) (pos : Nat) (xs : Batch) (candidate : Int)
    (veto : Bool) (bad : veto = true ∨ candidate ≠ alerts xs) (credit : s.cursor < 16) :
    let retry := attempt (attempt s pos xs candidate veto) pos xs
      (xs.map mask.value).sum false
    retry = ⟨s.cursor + 1, pos, alerts xs⟩ ∧ 16 - retry.cursor + 1 = 16 - s.cursor := by
  rw [rejected _ _ _ _ _ bad, batch_value]
  simp [attempt]
  omega

open Recompile.RV64 in
-- Two independent fresh entries, each consuming one instruction. Only
-- a0 is used by the mathematical update. The caller provides the overlap.
theorem slide_blocks (s : Committed) (x y : Int) (shared : Batch)
    (width : shared.length = 7) (valid : s.count = alerts (x :: shared))
    (hx : -128 ≤ x ∧ x < 128) (hy : -128 ≤ y ∧ y < 128) (a b : Reg) :
    ∃ out inc : Reg,
      exec (emit mask .single) 1 (word x) a = some (out, a, 0) ∧
      exec (emit mask .single) 1 (word y) b = some (inc, b, 0) ∧
      attempt s (s.position + 1) (shared ++ [y])
        (s.count - out.toInt + inc.toInt) false =
          ⟨s.cursor + 1, s.position + 1, alerts (shared ++ [y])⟩ := by
  refine ⟨word (mask.value x), word (mask.value y), ?_, ?_, ?_⟩
  · exact AxiomProofs.Recompile.RV64.exec_emit mask .single x (by omega) (by omega) a 0
  · exact AxiomProofs.Recompile.RV64.exec_emit mask .single y (by omega) (by omega) b 0
  · have bit (z : Int) : (word (mask.value z)).toInt = mask.value z := by
      rw [AxiomProofs.Recompile.Mask.value_eq]
      split <;> decide
    rw [bit, bit, ← slide, (slide_exact x y shared width s.count valid).2.2.2.2]
    simp [attempt]

open Recompile.RV64 in
theorem slideTwo_blocks (s : Committed) (x₀ x₁ y₀ y₁ : Int) (shared : Batch)
    (width : shared.length = 6) (valid : s.count = alerts (x₀ :: x₁ :: shared))
    (hx₀ : -128 ≤ x₀ ∧ x₀ < 128) (hx₁ : -128 ≤ x₁ ∧ x₁ < 128)
    (hy₀ : -128 ≤ y₀ ∧ y₀ < 128) (hy₁ : -128 ≤ y₁ ∧ y₁ < 128)
    (a b c d : Reg) :
    ∃ u v w z : Reg,
      exec (emit mask .single) 1 (word x₀) a = some (u, a, 0) ∧
      exec (emit mask .single) 1 (word x₁) b = some (v, b, 0) ∧
      exec (emit mask .single) 1 (word y₀) c = some (w, c, 0) ∧
      exec (emit mask .single) 1 (word y₁) d = some (z, d, 0) ∧
      attempt s (s.position + 2) (shared ++ [y₀, y₁])
        (s.count - u.toInt - v.toInt + w.toInt + z.toInt) false =
          ⟨s.cursor + 1, s.position + 2, alerts (shared ++ [y₀, y₁])⟩ := by
  refine ⟨word (mask.value x₀), word (mask.value x₁),
    word (mask.value y₀), word (mask.value y₁), ?_, ?_, ?_, ?_, ?_⟩
  · exact AxiomProofs.Recompile.RV64.exec_emit mask .single x₀ (by omega) (by omega) a 0
  · exact AxiomProofs.Recompile.RV64.exec_emit mask .single x₁ (by omega) (by omega) b 0
  · exact AxiomProofs.Recompile.RV64.exec_emit mask .single y₀ (by omega) (by omega) c 0
  · exact AxiomProofs.Recompile.RV64.exec_emit mask .single y₁ (by omega) (by omega) d 0
  · have bit (x : Int) : (word (mask.value x)).toInt = mask.value x := by
      rw [AxiomProofs.Recompile.Mask.value_eq]
      split <;> decide
    obtain ⟨_, _, _, _, _, _, _, _, eq⟩ :=
      slideTwo_exact x₀ x₁ y₀ y₁ shared width s.count valid
    rw [bit, bit, bit, bit, ← slideTwo, eq]
    simp [attempt]

-- The last window has no subsequent slide that could expose a bad
-- cache entry. Check its committed state and exhausted credit directly.
theorem last_mismatch (s : Committed) (last : s.cursor = 15) (pos : Nat) (xs : Batch) :
    let n := alerts xs
    let corrupt := if n % 2 = 0 then n + 1 else n - 1
    let privateState := attempt s pos xs corrupt false
    let retry := attempt privateState pos xs (xs.map mask.value).sum false
    privateState = s ∧ retry = ⟨16, pos, n⟩ ∧ 16 - retry.cursor = 0 := by
  dsimp only
  have bad : (if alerts xs % 2 = 0 then alerts xs + 1 else alerts xs - 1) ≠ alerts xs := by
    split <;> omega
  rw [rejected _ _ _ _ _ (Or.inr bad), batch_value]
  simp [attempt, last]

-- After a suspension the old cache can have arbitrary contents. A
-- fresh full sum supplies the exact count for the next two-step slide.
theorem reseed_slideTwo (s : Committed) (credit : s.cursor + 2 ≤ 16) (pos : Nat)
    (x₀ x₁ y₀ y₁ : Int) (shared : Batch) (width : shared.length = 6) :
    let xs := x₀ :: x₁ :: shared
    let ys := shared ++ [y₀, y₁]
    let seed := attempt s pos xs (xs.map mask.value).sum false
    let next := attempt seed (seed.position + 2) ys
      (slideTwo seed.count x₀ x₁ y₀ y₁) false
    next = ⟨s.cursor + 2, pos + 2, alerts ys⟩ ∧
      16 - next.cursor + 2 = 16 - s.cursor := by
  obtain ⟨_, _, _, _, _, _, _, _, eq⟩ :=
    slideTwo_exact x₀ x₁ y₀ y₁ shared width _ rfl
  dsimp only
  rw [batch_value]
  simp [attempt, eq]
  omega

-- Model two independent seeds at completed dispatches. A valid seed
-- refers to that job's last committed position and count. Staging is
-- assumed here. A successful undo consumes the one saved setting.
structure Live where
  active : Bool
  undo : Option Bool
  committed : Bool → Committed
  seeded : Bool → Bool

def changeRoll (s : Live) (request : Option Bool) (trialOK : Bool) : Live :=
  let next := request.getD (s.undo.getD s.active)
  if next == s.active || (next && !trialOK) then s
  else ⟨next, if request.isSome then some s.active else none, s.committed, fun _ => false⟩

theorem disable_clears (s : Live) (on : s.active = true) :
    changeRoll s (some false) true =
      ⟨false, some true, s.committed, fun _ => false⟩ := by
  simp [changeRoll, on]

theorem restore_after_failure (s : Live) (off : s.active = false) (undo : s.undo = some true) :
    let failed := changeRoll s (some true) false
    let restored := changeRoll failed none true
    failed = s ∧ restored = ⟨true, none, s.committed, fun _ => false⟩ ∧
      changeRoll restored none true = restored := by
  simp [changeRoll, off, undo]

-- Full recomputation after a boundary and on retry. The checking
-- step also handles an arbitrary bad fast result on a seeded job.
def proposal (s : Live) (job : Bool) (xs : Batch) (fast : Int) : Int :=
  if s.active && s.seeded job then fast else (xs.map mask.value).sum

def publish (s : Live) (job : Bool) (pos : Nat) (xs : Batch) (fast : Int)
    (veto suspend : Bool) : Live :=
  let n := proposal s job xs fast
  let first := attempt (s.committed job) pos xs n veto
  let final := if veto || n != alerts xs then
      attempt first pos xs (xs.map mask.value).sum false else first
  { s with
    committed := fun j => if j = job then final else s.committed j
    seeded := fun j => if j = job then s.active && !suspend else s.seeded j }

theorem publish_checked (s : Live) (job : Bool) (pos : Nat) (xs : Batch)
    (fast : Int) (veto suspend : Bool) (credit : (s.committed job).cursor < 16) :
    let t := publish s job pos xs fast veto suspend
    t.committed job = ⟨(s.committed job).cursor + 1, pos, alerts xs⟩ ∧
      16 - (t.committed job).cursor + 1 = 16 - (s.committed job).cursor ∧
      t.seeded job = (s.active && !suspend) ∧
      t.committed (!job) = s.committed (!job) ∧ t.seeded (!job) = s.seeded (!job) := by
  have diff : (!job) ≠ job := by cases job <;> decide
  by_cases h : proposal s job xs fast = alerts xs
  · cases veto <;> simp [publish, attempt, diff, h, batch_value] <;> omega
  · simp [publish, attempt, diff, h, batch_value]
    omega

theorem off_preserved (s : Live) (off : s.active = false) (cold : ∀ j, s.seeded j = false)
    (job : Bool) (pos : Nat) (xs : Batch) (fast : Int) (veto suspend : Bool) :
    let t := publish s job pos xs fast veto suspend
    t.active = false ∧ t.undo = s.undo ∧ ∀ j, t.seeded j = false := by
  simp [publish, off, cold]

-- The stream at a given job and position is immutable. The cache need
-- not say anything about an invalid entry, even if its count looks right.
def cacheOK (window : Bool → Nat → Batch) (s : Live) : Prop :=
  ∀ j, s.seeded j = true →
    let record := s.committed j
    s.active = true ∧ 0 < record.cursor ∧ record.cursor ≤ 16 ∧
      record.count = alerts (window j record.position)

theorem change_cacheOK {window : Bool → Nat → Batch} {s : Live} (h : cacheOK window s)
    (request : Option Bool) (trialOK : Bool) :
    cacheOK window (changeRoll s request trialOK) := by
  unfold changeRoll
  dsimp only
  split
  · exact h
  · simp [cacheOK]

theorem publish_cacheOK {window : Bool → Nat → Batch} {s : Live} (h : cacheOK window s)
    (job : Bool) (pos : Nat) (fast : Int) (veto suspend : Bool)
    (credit : (s.committed job).cursor < 16) :
    cacheOK window (publish s job pos (window job pos) fast veto suspend) := by
  obtain ⟨value, _, seed, other, peer⟩ :=
    publish_checked s job pos (window job pos) fast veto suspend credit
  intro j seeded
  have casesJob : j = job ∨ j = (!job) := by cases j <;> cases job <;> decide
  rcases casesJob with rfl | rfl
  · rw [seed, Bool.and_eq_true] at seeded
    rw [value]
    exact ⟨seeded.1, Nat.zero_lt_succ _, credit, rfl⟩
  · rw [peer] at seeded
    rw [other]
    exact h _ seeded

open Recompile.RV64 in
-- Each call starts fresh. Discard scratch and sum only the returned a0.
def blockSum (f : Form) (scratch : Reg) (xs : Batch) : Option Int := do
  let bits ← xs.mapM fun x => do
    let (a, _, _) ← exec (emit mask f) (cost f) (word x) scratch
    return a.toInt
  return bits.sum

open Recompile.RV64 in
theorem blockSum_exact (f : Form) (scratch : Reg) (xs : Batch)
    (signed : ∀ x ∈ xs, -128 ≤ x ∧ x < 128) :
    blockSum f scratch xs = some (alerts xs) := by
  have bits : (xs.mapM fun x => do
      let (a, _, _) ← exec (emit mask f) (cost f) (word x) scratch
      return a.toInt) = some (xs.map mask.value) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have bounds := signed x (by simp)
      have step := AxiomProofs.Recompile.RV64.exec_emit mask f x
        (by omega) (by omega) scratch 0
      have bit : (word (mask.value x)).toInt = mask.value x := by
        rw [AxiomProofs.Recompile.Mask.value_eq]
        split <;> decide
      rw [Nat.zero_add] at step
      rw [List.mapM_cons, step, ih (fun y hy => signed y (by simp [hy]))]
      simp [bit]
  rw [blockSum, bits]
  simp [batch_value]

open Recompile.RV64 in
theorem fresh_seed (s : Live) (on : s.active = true) (job : Bool)
    (cold : s.seeded job = false) (credit : (s.committed job).cursor < 16)
    (pos : Nat) (xs : Batch) (signed : ∀ x ∈ xs, -128 ≤ x ∧ x < 128)
    (stale : Int) (scratch : Reg) (veto : Bool) :
    let t := publish s job pos xs stale veto false
    blockSum .single scratch xs = some (proposal s job xs stale) ∧
      blockSum .pair scratch xs = some (t.committed job).count ∧
      t.seeded job = true ∧ t.seeded (!job) = s.seeded (!job) := by
  obtain ⟨value, _, seed, _, peer⟩ := publish_checked s job pos xs stale veto false credit
  simp [blockSum_exact _ _ _ signed, proposal, cold, batch_value, value, seed, on, peer]

-- Bit zero denotes the oldest sample. Define the representation directly
-- from intent, independently of the emitted predicate and of the update.
def packed : Batch → Int
  | [] => 0
  | x :: xs => (if x ≤ 6 then 1 else 0) + 2 * packed xs

def population : Nat → Int → Int
  | 0, _ => 0
  | n + 1, b => b % 2 + population n (b / 2)

theorem packed_spec (xs : Batch) :
    0 ≤ packed xs ∧ packed xs < 2 ^ xs.length ∧
    population xs.length (packed xs) = alerts xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have bit : (if x ≤ 6 then (1 : Int) else 0) = 0 ∨
               (if x ≤ 6 then (1 : Int) else 0) = 1 := by split <;> simp
    have rest : packed (x :: xs) / 2 = packed xs := by rw [packed]; omega
    rw [List.length_cons, Int.pow_succ, population, rest, ih.2.2, packed]
    simp only [alerts, List.map_cons, List.sum_cons]
    omega

theorem packed_snoc (xs : Batch) (y : Int) :
    packed (xs ++ [y]) = packed xs + 2 ^ xs.length * mask.value y := by
  induction xs with
  | nil =>
    have h : y < mask.cut ↔ y ≤ 6 := by change y < 7 ↔ _; omega
    simp [packed, AxiomProofs.Recompile.Mask.value_eq, h]
  | cons x xs ih =>
    rw [List.cons_append, packed, ih, packed, List.length_cons, Int.pow_succ,
        Int.mul_comm (2 ^ xs.length) 2, Int.mul_assoc]
    omega

structure ByteWindow where
  count : Int
  bits : Int

def encode (xs : Batch) : ByteWindow := ⟨alerts xs, packed xs⟩

def pushBit (s : ByteWindow) (incoming : Int) : ByteWindow :=
  ⟨s.count - s.bits % 2 + incoming, s.bits / 2 + 128 * incoming⟩

theorem push_exact (x y : Int) (shared : Batch) (width : shared.length = 7) :
    let s := encode (x :: shared)
    let next := pushBit s (mask.value y)
    0 ≤ s.count - s.bits % 2 ∧ s.count - s.bits % 2 ≤ 7 ∧
      next = encode (shared ++ [y]) ∧ 0 ≤ next.bits ∧ next.bits < 256 ∧
      population 8 next.bits = next.count := by
  have head : packed (x :: shared) % 2 = mask.value x ∧
      packed (x :: shared) / 2 = packed shared := by
    have h : x < mask.cut ↔ x ≤ 6 := by change x < 7 ↔ _; omega
    simp only [packed, AxiomProofs.Recompile.Mask.value_eq, h]
    split <;> omega
  obtain ⟨lo, hi, _, _, eq⟩ := slide_exact x y shared width _ rfl
  have step : pushBit (encode (x :: shared)) (mask.value y) = encode (shared ++ [y]) := by
    unfold slide at eq
    simp only [pushBit, encode, head.1, head.2, eq, packed_snoc, width]
    rfl
  have spec := packed_spec (shared ++ [y])
  rw [List.length_append, width] at spec
  dsimp only
  rw [step]
  exact ⟨by simpa only [encode, head.1] using lo, by simpa only [encode, head.1] using hi,
    rfl, spec⟩

open Recompile.RV64 in
theorem push_block (x y : Int) (shared : Batch) (width : shared.length = 7)
    (signed : -128 ≤ y ∧ y < 128) (scratch : Reg) :
    ∃ bit : Reg, exec (emit mask .single) 1 (word y) scratch = some (bit, scratch, 0) ∧
      pushBit (encode (x :: shared)) bit.toInt = encode (shared ++ [y]) := by
  refine ⟨word (mask.value y), ?_, ?_⟩
  · exact AxiomProofs.Recompile.RV64.exec_emit mask .single y (by omega) (by omega) scratch 0
  · have bit : (word (mask.value y)).toInt = mask.value y := by
      rw [AxiomProofs.Recompile.Mask.value_eq]
      split <;> decide
    rw [bit]
    exact (push_exact x y shared width).2.2.1

open Recompile.RV64 in
theorem push_two_blocks (x₀ x₁ y₀ y₁ : Int) (shared : Batch) (width : shared.length = 6)
    (h₀ : -128 ≤ y₀ ∧ y₀ < 128) (h₁ : -128 ≤ y₁ ∧ y₁ < 128) (a b : Reg) :
    ∃ u v : Reg, exec (emit mask .single) 1 (word y₀) a = some (u, a, 0) ∧
      exec (emit mask .single) 1 (word y₁) b = some (v, b, 0) ∧
      pushBit (pushBit (encode (x₀ :: x₁ :: shared)) u.toInt) v.toInt =
        encode (shared ++ [y₀, y₁]) := by
  obtain ⟨u, hu, first⟩ := push_block x₀ y₀ (x₁ :: shared) (by simp [width]) h₀ a
  obtain ⟨v, hv, second⟩ := push_block x₁ y₁ (shared ++ [y₀]) (by simp [width]) h₁ b
  refine ⟨u, v, hu, hv, ?_⟩
  rw [first]
  simpa using second

-- Extend the existing two-job invariant. Invalid entries carry zero,
-- which is also a legitimate byte for a seeded all-clear window.
def byteOK (window : Bool → Nat → Batch) (s : Live) (bytes : Bool → Int) : Prop :=
  cacheOK window s ∧ ∀ j, bytes j =
    if s.seeded j then packed (window j (s.committed j).position) else 0

theorem change_byteOK {window : Bool → Nat → Batch} {s : Live} {bytes : Bool → Int}
    (ok : byteOK window s bytes) (request : Option Bool) (trialOK : Bool) :
    let t := changeRoll s request trialOK
    byteOK window t (if t.active = s.active then bytes else fun _ => 0) := by
  refine ⟨change_cacheOK ok.1 request trialOK, ?_⟩
  unfold changeRoll
  dsimp only
  split
  · simpa using ok.2
  · rename_i changed
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at changed
    simp [changed.1]

theorem publish_byteOK {window : Bool → Nat → Batch} {s : Live} {bytes : Bool → Int}
    (ok : byteOK window s bytes) (job : Bool) (pos : Nat) (candidate : ByteWindow)
    (suspend : Bool) (credit : (s.committed job).cursor < 16) :
    let xs := window job pos
    let t := publish s job pos xs candidate.count (candidate.bits != packed xs) suspend
    let updated := fun j => if j = job then
        (if s.active && !suspend then packed xs else 0) else bytes j
    byteOK window t updated := by
  dsimp only
  refine ⟨publish_cacheOK ok.1 job pos _ _ suspend credit, ?_⟩
  obtain ⟨value, _, seed, other, peer⟩ := publish_checked s job pos (window job pos)
    candidate.count (candidate.bits != packed (window job pos)) suspend credit
  intro j
  have casesJob : j = job ∨ j = (!job) := by cases j <;> cases job <;> decide
  rcases casesJob with rfl | rfl
  · simp [value, seed]
  · have diff : (!job) ≠ job := by cases job <;> decide
    simp [diff, other, peer, ok.2]

-- A swapped pair can survive both the shift and a population check.
-- The byte comparison alone forces a private retry in this case.
theorem stale_retry (s : Committed) (pos : Nat) (xs : Batch) (w : ByteWindow)
    (same : w.count = alerts xs) (bad : w.bits ≠ packed xs) (credit : s.cursor < 16) :
    let first := attempt s pos xs w.count (w.bits != packed xs)
    first = s ∧ attempt first pos xs (xs.map mask.value).sum false =
      ⟨s.cursor + 1, pos, w.count⟩ := by
  have veto : (w.bits != packed xs) = true := by simp [bad]
  exact ⟨rejected _ _ _ _ _ (Or.inl veto),
    by rw [(retry_once s pos xs w.count _ (Or.inl veto) credit).1, same]⟩

-- Per-job planning at fresh replay boundaries. Positive strides from
-- start zero let the guest summarize all observations in one subtraction.
theorem stride_excess (steps : List Nat) (forward : ∀ d ∈ steps, 0 < d)
    (length : steps.length = 15) (fits : steps.sum ≤ 30) :
    let extra := steps.sum - 15
    extra = (steps.map (· - 1)).sum ∧ extra < 16 := by
  have total : (steps.map (· - 1)).sum + steps.length = steps.sum := by
    clear length fits
    induction steps with
    | nil => rfl
    | cons d ds ih =>
      have pos := forward d (by simp)
      have rest := ih (fun x hx => forward x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  dsimp only
  omega

abbrev Scores := Bool → Fin 16

def changeScores (s : Live) (scores : Scores) (request : Option Bool) (ok : Bool) : Scores :=
  if (changeRoll s request ok).active = s.active then scores else fun _ => 0

theorem scores_reset (s : Live) (scores : Scores) (on : s.active = true) :
    let off := changeRoll s (some false) true
    changeScores s scores (some false) true = (fun _ => 0) ∧
    changeScores off scores (some true) false = scores ∧
    changeScores off scores none true = (fun _ => 0) := by
  simp [changeScores, changeRoll, on]

-- A missing fast result denotes an unseeded window or a jump.
-- Apply the injected fault after selecting the plan, even on a full sum.
def learnedOffer (score : Fin 16) (xs : Batch) (fast : Option Int) (fault : Bool) : Int :=
  let full := (xs.map mask.value).sum
  let n := if score.val ≤ 11 then fast.getD full else full
  if fault then (if n % 2 = 0 then n + 1 else n - 1) else n

def learnedStep (s : Committed) (score : Fin 16) (pos : Nat) (xs : Batch)
    (fast : Option Int) (fault : Bool) : Committed × Bool :=
  let n := learnedOffer score xs fast fault
  let first := attempt s pos xs n false
  if n != alerts xs then (attempt first pos xs (xs.map mask.value).sum false, true)
  else (first, false)

theorem learned_checked (s : Committed) (score : Fin 16) (pos : Nat) (xs : Batch)
    (fast : Option Int) (fault : Bool) (credit : s.cursor < 16) :
    let t := learnedStep s score pos xs fast fault
    t.1 = ⟨s.cursor + 1, pos, alerts xs⟩ ∧
      16 - t.1.cursor + 1 = 16 - s.cursor := by
  unfold learnedStep
  dsimp only
  split
  · rename_i bad
    exact retry_once s pos xs _ false (Or.inr (by simpa using bad)) credit
  · rename_i good
    simp at good
    simp [attempt, good]
    omega

-- If available, the rolling count is supplied by an exact slide.
-- Both branches then retry precisely on the injected low-bit error.
theorem learned_retry (s : Committed) (score : Fin 16) (pos : Nat) (xs : Batch)
    (fast : Option Int) (correct : ∀ n ∈ fast, n = alerts xs) (fault : Bool) :
    (learnedStep s score pos xs fast fault).2 = fault := by
  have choice : (if score.val ≤ 11 then fast.getD (alerts xs) else alerts xs) =
      alerts xs := by
    cases fast with
    | none => simp
    | some n => simp [correct n rfl]
  have bad : (if alerts xs % 2 = 0 then alerts xs + 1 else alerts xs - 1) ≠ alerts xs := by
    split <;> omega
  cases fault <;> simp only [learnedStep, learnedOffer, batch_value, choice] <;> simp [bad]

-- Observation reads the final publication, including a recovered one.
theorem learned_last (s : Committed) (last : s.cursor = 15) (score : Fin 16)
    (steps : List Nat) (forward : ∀ d ∈ steps, 0 < d)
    (length : steps.length = 15) (fits : steps.sum ≤ 30)
    (xs : Batch) (fast : Option Int) (correct : ∀ n ∈ fast, n = alerts xs) :
    let t := learnedStep s score steps.sum xs fast true
    let extra := t.1.position - 15
    t.2 = true ∧ t.1.cursor = 16 ∧ t.1.count = alerts xs ∧
      extra = (steps.map (· - 1)).sum ∧ extra < 16 := by
  have final := (learned_checked s score steps.sum xs fast true (by omega)).1
  dsimp only
  rw [learned_retry s score steps.sum xs fast correct, final, last]
  exact ⟨rfl, rfl, rfl, stride_excess steps forward length fits⟩

-- Publication of a window and replacement of the two replay scores
-- have different completion conditions. Pending scores are arbitrary
-- here. learned_last justifies their arithmetic on a recovered window.
def finishScores (old pending : Scores) (a b : Committed) : Scores :=
  if a.cursor = 16 ∧ b.cursor = 16 then pending else old

-- A's final offer missed. Allow the value presented after the pair
-- calculation to be corrupted too, unlike learnedStep's exact retry.
theorem final_retry_scores (a b : Committed) (last : a.cursor = 15)
    (old pending : Scores) (pos : Nat) (xs : Batch) (offer retry : Int)
    (miss : offer ≠ alerts xs) :
    let next := attempt (attempt a pos xs offer false) pos xs retry false
    next = (if retry = alerts xs then ⟨16, pos, alerts xs⟩ else a) ∧
      finishScores old pending next b =
        (if retry = alerts xs ∧ b.cursor = 16 then pending else old) := by
  dsimp only
  rw [rejected _ _ _ _ _ (Or.inr miss)]
  by_cases ok : retry = alerts xs
  · simp [attempt, ok, last, finishScores]
  · rw [rejected _ _ _ _ _ (Or.inr ok)]
    simp [ok, last, finishScores]

-- B owns the only remaining credit. Reuse the final attempt lemma
-- with the jobs exchanged, keeping the original order of both scores.
theorem final_b_retry_scores (a b : Committed) (done : a.cursor = 16)
    (last : b.cursor = 15) (old pending : Scores) (pos : Nat) (xs : Batch)
    (offer retry : Int) (miss : offer ≠ alerts xs) :
    let next := attempt (attempt b pos xs offer false) pos xs retry false
    if retry = alerts xs then
      next = ⟨16, pos, alerts xs⟩ ∧ a.cursor + next.cursor = 32 ∧
        finishScores old pending a next = pending
    else
      next = b ∧ a.cursor + next.cursor = 31 ∧ 16 - next.cursor = 1 ∧
        finishScores old pending a next = old := by
  have step := (final_retry_scores b a last old pending pos xs offer retry miss).1
  dsimp only
  rw [step]
  by_cases ok : retry = alerts xs <;> simp [ok, done, last, finishScores]

def serve : List Bool → List Batch → Option (List Record)
  | [], [] => some []
  | [], _ :: _ | _ :: _, [] => none
  | false :: rest, x :: xs => serve rest (x :: xs)
  | true :: rest, x :: xs => do
    let tail ← serve rest xs
    return (xs.length + 1, (x.map mask.value).sum) :: tail

theorem ordered_once {events : List Bool} {work : List Batch} {out : List Record}
    (ok : serve events work = some out) :
    out = intent work ∧ events.count true = work.length := by
  induction events generalizing work out with
  | nil =>
    cases work <;> simp [serve] at ok
    subst out
    simp [intent]
  | cons e es ih =>
    cases work with
    | nil => cases e <;> simp [serve] at ok
    | cons x xs =>
      cases e with
      | false =>
        have h := ih (work := x :: xs) ok
        simpa using h
      | true =>
        rw [serve] at ok
        obtain ⟨tail, ht, ho⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨rfl, hc⟩ := ih ht
        simp at ho
        subst out
        simp [intent, batch_value, hc]

-- One readiness observation per commit. A dispatch must yield when the
-- other job has waited for two commits, even in the middle of a quantum.
def waitAfter (wait : Nat) (ready served : Bool) : Nat :=
  if ready && !served then wait + 1 else 0

theorem bounded_wait (wait : Nat) (ready served : Bool)
    (bound : wait ≤ 2) (yieldAtLimit : wait = 2 → ready = true → served = true) :
    waitAfter wait ready served ≤ 2 := by
  cases ready <;> cases served <;> simp [waitAfter] at * <;> omega

-- Model the common override separately from quantum selection. The next
-- proposed job can be arbitrary. Only one job can be waiting after a commit.
def valid (a b : Nat) : Prop := a ≤ 2 ∧ b ≤ 2 ∧ (a = 0 ∨ b = 0)

def chooseB (a b : Nat) (readyA readyB preferB : Bool) : Bool :=
  readyB && (!readyA || (a != 2 && (b == 2 || preferB)))

theorem guarded_step {a b : Nat} (readyA readyB preferB : Bool)
    (h : valid a b) :
    let pick := chooseB a b readyA readyB preferB
    valid (waitAfter a readyA (!pick)) (waitAfter b readyB pick) := by
  dsimp only
  obtain ⟨ha, hb, hz⟩ := h
  refine ⟨bounded_wait _ _ _ ha ?_, bounded_wait _ _ _ hb ?_, ?_⟩
  · intro hs hr
    simp [chooseB, hs, hr]
  · intro hs hr
    have : a ≠ 2 := by omega
    simp [chooseB, hs, hr, this]
  · cases chooseB a b readyA readyB preferB <;> simp [waitAfter]

#guard serve [false, true] [[-1,6,7]] == some [(1,2)]
#guard serve [true, true] [[7]] == none
#guard serve [false] [[7]] == none

-- Cover every possible start including the final stride-two window.
def streams : List (List Int) :=
  [[-128, -2, 0, 6, 6, -7, 1, 5, 7, 8, 9, 127, 7, 8, 12, 10, -3, 4, 7, -1, 1, 8, 6,
    8, 9, 11, 127, 7, -5, 6, 0, -1, 6, -128, 7, 10, 5, 4],
   [7, 9, 6, -1, 0, 10, 8, 7, -8, 6, 2, 0, 6, -128, -3, 9, 7, 11, 10, 8, 8, 5, 127,
    -4, 6, -1, 5, 0, -2, 8, 7, 9, 12, 8, 6, -7, 127, -128]]

def windows (xs : List Int) : List Batch :=
  (List.range 31).map fun i => (xs.drop i).take 8

#guard streams.all fun xs => xs.length == 38 && (windows xs).all (·.length == 8)

-- ls changes the copy of B from 127 to 223 just before advancing to C.
example :
    let xs := streams[0]!
    let b := encode ((xs.drop 1).take 8)
    let c := encode ((xs.drop 2).take 8)
    let corrupt := pushBit { b with bits := 223 } (mask.value xs[9]!)
    b.bits = 127 ∧ population 8 223 = b.count ∧ c.bits = 63 ∧
      corrupt.bits = 111 ∧ population 8 corrupt.bits = c.count ∧
      corrupt.count = c.count ∧ corrupt.bits ≠ c.bits := by decide

end Schedule

def main : IO Unit := do
  for xs in Schedule.streams do
    IO.println ((Schedule.intent (Schedule.windows xs)).map Prod.snd)
