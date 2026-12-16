/- Initialization only. Each active write has a known natural offset and
   length. Payloads are indexed relative to that offset. No segment reads. -/
namespace Cybersprite.OrderedZero

abbrev Memory := Nat → UInt8

structure Write where
  start : Nat
  len : Nat
  payload : Nat → UInt8

def fill (start len : Nat) (byte : UInt8) : Write :=
  ⟨start, len, fun _ => byte⟩

inductive Result where
  | done (bytes : Memory)
  | trap (bytes : Memory)

-- Forward semantics. An invalid write stops before changing any byte.
def run (limit : Nat) (m : Memory) : List Write → Result
  | [] => .done m
  | w :: ws =>
    if w.start + w.len ≤ limit then
      run limit (fun i =>
        if w.start ≤ i ∧ i < w.start + w.len then w.payload (i - w.start) else m i) ws
    else .trap m

def fits (limit : Nat) (ws : List Write) : Bool :=
  ws.all fun w => decide (w.start + w.len ≤ limit)

-- Search backwards for the last writer, including an explicit zero.
def readAt (i : Nat) (w : Write) : Option UInt8 :=
  if w.start ≤ i ∧ i < w.start + w.len then some (w.payload (i - w.start)) else none

def lastByte (m : Memory) (ws : List Write) (i : Nat) : UInt8 :=
  (ws.reverse.findSome? (readAt i)).getD (m i)

def sameInit (limit : Nat) (m : Memory) (ws : List Write) (start len : Nat) : Bool :=
  fits limit ws && decide (start + len ≤ limit) &&
    (List.range len).all fun k => lastByte m ws (start + k) == 0

def Preserves (limit : Nat) (m : Memory) (ws : List Write) (start len : Nat) : Prop :=
  ∃ out, run limit m ws = .done out ∧
    run limit m (ws ++ [fill start len 0]) = .done out

theorem run_done_iff (limit : Nat) (m out : Memory) (ws : List Write) :
    run limit m ws = .done out ↔ fits limit ws = true ∧ lastByte m ws = out := by
  induction ws generalizing m with
  | nil => simp [run, fits, show lastByte m [] = m by rfl]
  | cons w ws ih =>
    have step : lastByte m (w :: ws) = lastByte (fun i =>
        if w.start ≤ i ∧ i < w.start + w.len then w.payload (i - w.start) else m i) ws := by
      funext i
      unfold lastByte
      rw [List.reverse_cons, List.findSome?_append]
      cases ws.reverse.findSome? (readAt i) with
      | some b => rfl
      | none =>
        by_cases h : w.start ≤ i ∧ i < w.start + w.len <;>
          simp [readAt, h]
    rw [run, step]
    split <;> simp_all only [fits, List.all_cons, decide_eq_true_eq,
      Bool.and_eq_true, true_and, false_and, reduceCtorEq]

theorem sameInit_iff (limit : Nat) (m : Memory) (ws : List Write) (start len : Nat) :
    sameInit limit m ws start len = true ↔ Preserves limit m ws start len := by
  have final (i : Nat) : lastByte m (ws ++ [fill start len 0]) i =
      if start ≤ i ∧ i < start + len then 0 else lastByte m ws i := by
    by_cases h : start ≤ i ∧ i < start + len <;>
      simp [lastByte, List.reverse_append, readAt, fill, h]
  unfold fill at final
  simp only [sameInit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq, Preserves, run_done_iff, fits, List.all_append,
    List.all_cons, List.all_nil, Bool.and_true, fill]
  constructor
  · rintro ⟨⟨hp, hc⟩, hz⟩
    refine ⟨lastByte m ws, ⟨hp, rfl⟩, ⟨hp, hc⟩, ?_⟩
    funext i
    rw [final]
    split
    · have hit := hz (i - start) (by omega)
      rw [show start + (i - start) = i by omega] at hit
      exact hit.symm
    · rfl
  · rintro ⟨_, ⟨hp, rfl⟩, ⟨_, hc⟩, heq⟩
    refine ⟨⟨hp, hc⟩, ?_⟩
    intro k hk
    have hit := congrFun heq (start + k)
    rw [final, ite_eq_left (by omega)] at hit
    exact hit.symm

-- The geometry is an assumption here. The pinned file headers are checked
-- separately by the lane tests. No payload bytes from the game are needed.
theorem watris_ranges (a b : Nat → UInt8) :
    Preserves 65536 (fun _ => 0) [⟨6560, 169, a⟩, ⟨6736, 56, b⟩] 6800 272 := by
  rw [← sameInit_iff]
  simp only [sameInit, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨by simp [fits], ?_⟩
  intro k hk
  simp [lastByte, readAt, show ¬6800 + k < 6736 + 56 by omega,
    show ¬6800 + k < 6560 + 169 by omega]

end Cybersprite.OrderedZero

namespace Cybersprite.OrderedZero.Fixtures

structure Case where
  first : Nat
  a : List UInt8
  second : Nat
  b : List UInt8
  seed7 : UInt8

def cases : List Case := [
  ⟨4, [5,5,5,5], 8, [0,0], 0⟩,
  ⟨4, [5,5,5,5], 4, [0,0,0], 0⟩,
  ⟨4, [5,5,5,5], 4, [0,0,0,0], 0⟩,
  ⟨4, [0,0,0,0], 4, [5,5,5,5], 0⟩,
  ⟨4, [5,5,5,5], 15, [8,9], 0⟩,
  ⟨17, [], 4, [5], 0⟩,
  ⟨3, [9,5,0,5,0], 4, [0,0,0], 0⟩,
  ⟨3, [9,5,0,5,0], 4, [0,8,0], 0⟩,
  ⟨0, [5], 8, [9], 0⟩,
  ⟨0, [5], 8, [9], 1⟩]

def write (start : Nat) (bytes : List UInt8) : Write :=
  ⟨start, bytes.length, fun i => bytes[i]?.getD 0⟩

def Case.host (r : Case) : Memory := fun i => if i = 7 then r.seed7 else 0
def Case.plan (r : Case) := [write r.first r.a, write r.second r.b]
def Case.equal (r : Case) := sameInit 16 r.host r.plan 4 4

theorem decisions : cases.map Case.equal =
    [false, false, true, false, false, false, true, false, true, false] := by decide

def snapshot : Result → String
  | .done m => s!"[\"done\", {(List.range 16).map m}]"
  | .trap m => s!"[\"trap\", {(List.range 16).map m}]"

end Cybersprite.OrderedZero.Fixtures

open Cybersprite.OrderedZero Cybersprite.OrderedZero.Fixtures

def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do return 2
  for r in cases do
    let src := run 16 r.host (r.plan ++ [fill 4 4 0])
    let dst := run 16 r.host r.plan
    IO.println (s!"[{r.first}, {r.a}, {r.second}, {r.b}, {r.seed7}, " ++
      s!"{r.equal}, {snapshot src}, {snapshot dst}]")
  return 0
