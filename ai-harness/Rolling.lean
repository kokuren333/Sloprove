import PredicateCore

/-! Offline COUNT_LT 7 controls. Only the compact source crosses stdin. -/
open Predicate Recompile.RV64

namespace Rolling

def permuted : List Int := [-2147483648, 7, -1, 8, 0, 2147483647, 6]

inductive Fault where
  | clean | third | both | swapThird | swapThirdFourth
deriving BEq

structure Trace where
  committed : List Nat := []
  singles : Nat := 0
  pairs : Nat := 0
  status : String := "direct"
  -- Test observations, separate from the published counts. Windows start at one.
  retried : List Nat := []
  swaps : List (Nat × List Nat × List Nat × Nat) := []

private def sample (bytes : Recompile.Wasm.Bytes) (fuel : Nat) (scratch : Reg)
    (x : Int) : Except String Nat := do
  let some (bit, t, 0) := exec bytes fuel (word x) 100 | throw "execution"
  unless t = scratch ∧ bit.toNat ≤ 1 do throw "register"
  return bit.toNat

-- Both modes check each complete frame against the original signed inputs.
-- Keep only verified bits and counts between windows. Retry at most once per run.
def run (offer prior : Artifact) (xs : List Int) (rolling : Bool)
    (fault : Fault) : Except String Trace := do
  recheck 7 offer
  unless offer.compact && xs.length == 7 &&
      xs.all (fun x => decide (-2147483648 ≤ x ∧ x < 2147483648)) do throw "input"
  let mut trace : Trace := {}
  let mut seed : List Nat := []
  let mut count := 0
  for i in [0:5] do
    let frame := (xs.drop i).take 3
    let expected := frame.map fun x => if x < 7 then 1 else 0
    let slide := rolling && i != 0
    let fresh ← (if slide then frame.drop 2 else frame).mapM (sample offer.single 1 100)
    trace := { trace with singles := trace.singles + fresh.length }
    let mut bits := fresh
    let mut trial := fresh.sum
    if slide then
      let old :: rest := seed | throw "missing seed"
      bits := rest ++ fresh
      trial := count - old + trial
    if i == 2 && (fault == .third || fault == .both) then trial := trial + 1
    if (i == 2 && (fault == .swapThird || fault == .swapThirdFourth)) ||
        (i == 3 && fault == .swapThirdFourth) then
      let [a, b, c] := bits | throw "window width"
      let changed := [b, a, c]
      trace := { trace with swaps := trace.swaps ++ [(i + 1, bits, changed, trial)] }
      bits := changed
    if bits != expected || trial != expected.sum then
      if trace.pairs != 0 then return { trace with status := "exhausted" }
      if prior.compact then return { trace with status := "reference" }
      if let .error reason := recheck 7 prior then return { trace with status := reason }
      bits ← frame.mapM (sample prior.pair 2 7)
      trace := { trace with pairs := trace.pairs + bits.length, status := "recovered",
                            retried := trace.retried ++ [i + 1] }
      trial := bits.sum
      if i == 2 && fault == .both then trial := trial + 1
      if bits != expected || trial != expected.sum then
        return { trace with status := "stopped" }
    seed := bits
    count := trial
    trace := { trace with committed := trace.committed ++ [count] }
  return trace

end Rolling

open Rolling in
def main : IO Unit := do
  let input ← IO.getStdin
  let some s := String.fromUTF8? (← input.read 49) | throw (IO.userError "encoding")
  let .ok offer := prepare 7 true s | throw (IO.userError "invalid control")
  let .ok prior := prepare 7 false (source false 7) | throw (IO.userError "no reference")
  IO.println s!"bound {offer.policy} {offer.pair} {offer.single}"
  IO.println s!"inputs {stream} {permuted}"
  let report := fun (label : String) (result : Except String Trace) => do
    match result with
    | .error reason => IO.println s!"{label} refused {reason}"
    | .ok t =>
      let swaps := t.swaps.map fun (window, before, after, count) =>
        s!"({window}, {before}, {after}, {count})"
      IO.println s!"{label} {t.status} {t.singles} {t.pairs} {t.committed} {t.retried} {swaps}"
  report "stale" (run { offer with policy := 1 } prior stream true .clean)
  report "changed" (run { offer with single := [0x13,0x25,0x85,0] } prior stream true .clean)
  report "static" (run offer prior stream false .clean)
  report "ordered" (run offer prior stream true .clean)
  report "staticPermuted" (run offer prior permuted false .clean)
  report "permuted" (run offer prior permuted true .clean)
  report "retry" (run offer prior stream true .third)
  report "terminal" (run offer prior stream true .both)
  report "stalePrior" (run offer { prior with policy := 1 } stream true .third)
  report "restart" (run offer prior stream true .clean)
  report "swap" (run offer prior permuted true .swapThird)
  report "later" (run offer prior permuted true .swapThirdFourth)
  report "restartPermuted" (run offer prior permuted true .clean)
