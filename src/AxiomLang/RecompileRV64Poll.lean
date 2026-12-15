import AxiomLang.RecompileRV64Frame

open Recompile.RV64.Adaptive
open Recompile.Wasm (Bytes)

namespace Recompile.RV64.Predicate

def pollLimit : Nat := 12

/-- Zero remaining still permits retirement. An extra poll poisons the frame. -/
inductive Intake where
  | collecting (left : Nat) (bound : left ≤ pollLimit) (buffer : Receiver)
  | expired (buffer : Receiver)

def beginFrame : Intake := .collecting pollLimit (Nat.le_refl _) reset

/-- Empty chunks consume the same allowance as data. No selector access here. -/
def poll : Intake → Bytes → Intake
  | .expired r, _ => .expired r
  | .collecting 0 _ r, _ => .expired r
  | .collecting (n+1) h r, b => .collecting n (Nat.le_of_succ_le h) (feed r b)

/-- Offline driver. Stop at the first excess event without reading its payload. -/
def polls : Intake → List Bytes → Intake
  | .expired r, _ => .expired r
  | i, [] => i
  | i, b :: bs => polls (poll i b) bs

/-- Only the caller can retire a complete frame and restore its allowance. -/
def retire (i : Intake) (s : State) (qs : List Request) :
    Intake × State × Option (List Report) :=
  match i with
  | .expired _ => (beginFrame, s, none)
  | .collecting _ _ r => (beginFrame, (finish r s qs).2)

def pollReplay (s : State) (chunks : List Bytes) (qs : List Request) :=
  retire (polls beginFrame chunks) s qs

/-- Offline history only. Thread the returned intake and selector across
independent boundaries. The guest need only keep the current pair. -/
def runFrames (i : Intake) (s : State) :
    List (List Bytes × List Request) → State × List (Option (List Report))
  | [] => (s, [])
  | (chunks, qs) :: rest =>
    let (j, t, out) := retire (polls i chunks) s qs
    let (u, outs) := runFrames j t rest
    (u, out :: outs)

end Recompile.RV64.Predicate
