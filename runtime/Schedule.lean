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

end Schedule

def main : IO Unit := do
  for xs in Schedule.streams do
    IO.println ((Schedule.intent (Schedule.windows xs)).map Prod.snd)
