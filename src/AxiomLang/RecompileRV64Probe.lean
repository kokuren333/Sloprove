import AxiomLang.RecompileRV64Monitor

/-! Select a fixed alarm policy before seeing the next batch. -/

open Recompile.RV64.Adaptive
open Recompile.Wasm (Bytes)

namespace Recompile.RV64.Predicate.Monitor.Probe

abbrev Counter := Fin 4

structure Batch where
  source : Bytes
  requests : List Request

def policy (d : Counter) : Policy := if d = 0 then .early else .full

/-- Only an early scan that exhausted the batch arms three full scans. -/
def advance (d : Counter) (calls : Nat) : Counter :=
  if d = 0 then (if calls = 8 then 3 else 0)
  else ⟨d.val - 1, by omega⟩

/-- Private audit. Both modes use the monitor's fixed, prevalidated blocks. -/
def inspect (d : Counter) (x : Batch) : Option Audit :=
  audit (policy d) .cold x.source x.requests

/-- Start at zero. The caller retains only the countdown across publications. -/
def step (d : Counter) (x : Batch) : Counter × Option Bool :=
  match inspect d x with
  | none => (d, none)
  | some a => (advance d a.events.length, some a.alarm)

end Recompile.RV64.Predicate.Monitor.Probe
