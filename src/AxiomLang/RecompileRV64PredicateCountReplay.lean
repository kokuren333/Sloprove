import AxiomLang.RecompileRV64Predicate
import AxiomLang.RecompileRV64CountRecovery

/-! Offline COUNT_LT 7. The proposal consists solely of source bytes.
The local caller supplies policy metadata, immutable windows and funding. -/

open Recompile.Wasm (Bytes)
open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
open Recompile.RV64.Adaptive.Schedule.Resume (fits)
open Recompile.RV64.Adaptive.Schedule.Resume.Fair (acceptWindow)

namespace Recompile.RV64.Predicate.CountReplay

structure Frame where
  window : Window
  -- Private count substitutions for the offline fault fixture only.
  first : Option UInt8 := none
  second : Option UInt8 := none

structure Batch where
  revision : UInt8
  bodyBudget : UInt16
  frames : List Frame

/-- Bound both byte buffers before comparing them. This interface requires
the exact compact contract even when the caller benchmarks the pair. -/
def validate (f : Frame) : Option Trial := do
  guard (fits f.window.last && eligible f.window.last)
  let e ← acceptWindow f.window
  return ⟨e,f.first,f.second⟩

/-- Reserve both passes for every window. No truncated or partially
validated batch can reach the rolling executor. -/
def preflight (b : Bytes) (batch : Batch) : Option (List Trial) :=
  let n := (batch.frames.take 17).length
  if batch.revision = 1 ∧ 0 < n ∧ n ≤ 16 ∧ 32 * n ≤ batch.bodyBudget.toNat ∧
      build b = some mask then
    batch.frames.mapM validate
  else none

inductive Outcome where
  | denied (unchanged : Option Cache)
  | executed (audit : Run)

def Outcome.slot : Outcome → Option Cache
  | .denied old => old
  | .executed r => r.slot

/-- Start with none. Only the returned local slot crosses invocations. -/
def replay (m : Mode) (old : Option Cache) (b : Bytes) (batch : Batch) : Outcome :=
  match preflight b batch with
  | none => .denied old
  | some xs => .executed (run m old (xs.map Command.submit))

structure Prices where
  rates : Rates
  source : Nat
  frame : Nat

/-- Preflight covers even a suffix never dispatched after a failed retry. -/
def charge (p : Prices) (m : Mode) (batch : Batch) (r : Run) :=
  p.source + p.frame * batch.frames.length + total p.rates m r

end Recompile.RV64.Predicate.CountReplay
