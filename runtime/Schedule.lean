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

-- Independent fixtures for the serial oracle. Each sliding window has
-- eight signed samples and positions 0 through 15 start a new window.
def streams : List (List Int) :=
  [[-128, -2, 0, 6, 6, -7, 1, 5, 7, 8, 9, 127, 7, 8, 12, 10, -3, 4, 7, -1, 1, 8, 6],
   [7, 9, 6, -1, 0, 10, 8, 7, -8, 6, 2, 0, 6, -128, -3, 9, 7, 11, 10, 8, 8, 5, 127]]

def windows (xs : List Int) : List Batch :=
  (List.range 16).map fun i => (xs.drop i).take 8

end Schedule

def main : IO Unit := do
  for xs in Schedule.streams do
    IO.println ((Schedule.intent (Schedule.windows xs)).map Prod.snd)
