import AxiomLang.RecompileRV64Predicate

open Recompile.RV64.Adaptive
open Recompile.Wasm (Bytes)

namespace Recompile.RV64.Predicate

/-- Only the caller signals frame boundaries. No selector or reports during input. -/
inductive Receiver where
  | pending (rev : Bytes) (fits : rev.length ≤ 9)
  | overflow

def reset : Receiver := .pending [] (by decide)

/-- Count byte transitions, including the first excess byte. -/
def Receiver.inspected : Receiver → Nat
  | .pending rev _ => rev.length
  | .overflow => 10

/-- Stop walking even the current chunk on overflow. -/
def feed : Receiver → Bytes → Receiver
  | .overflow, _ => .overflow
  | r, [] => r
  | .pending rev _, b :: bs =>
    if h : rev.length < 9 then feed (.pending (b :: rev) h) bs else .overflow

/-- One independent end event. Retire all buffered bytes on either outcome. -/
def finish (r : Receiver) (s : State) (qs : List Request) :
    Receiver × State × Option (List Report) :=
  match r with
  | .overflow => (reset, s, none)
  | .pending rev _ => (reset, replay s rev.reverse qs)

/-- Stop polling chunks as soon as the frame is known to be oversized. -/
def receive : Receiver → List Bytes → Receiver
  | .overflow, _ => .overflow
  | r, [] => r
  | r, x :: xs => receive (feed r x) xs

/-- Offline adapter for a finite sequence of chunks in exactly one frame. -/
def framedReplay (s : State) (chunks : List Bytes) (qs : List Request) :=
  finish (receive reset chunks) s qs

end Recompile.RV64.Predicate
