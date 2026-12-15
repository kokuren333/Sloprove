import AxiomLang.RecompileReplay

/-! Bounded detail service for synthetic review. The authoritative archive
and the original batch stay available at the sender throughout a transaction. -/

namespace Recompile.Review.Window

def recent (slots : Nat) (a : Archive) := a.drop (a.length - slots)

/-- Offline capacity oracle. Count from the oldest requested record through
the end. Missing requests still require a separate availability check. -/
def need (msg : List Header) : Archive → Nat
  | [] => 0
  | e :: es => if e.header ∈ msg then es.length + 1 else need msg es

def demand (changes extra : List Header) :=
  changes.filter (fun h => decide (h.status = .openPR)) ++ extra

/-- A miss discards the partial response and retries against the same snapshot. -/
def fetch (slots : Nat) (a : Archive) (msg : List Header) : Option Archive :=
  match recover (recent slots a) msg with
  | some ys => some ys
  | none => recover a msg

structure Report where
  checkpoint : Archive
  changes : List Header
  details : Archive
  deriving DecidableEq

/-- A successful review can contain a refused Wasm replacement. Lookup failure
instead aborts the entire review, including otherwise valid new records. -/
def review (lookup : Archive → List Header → Option Archive)
    (a batch : Archive) (extra : List Header) : Option Report := do
  let b ← scan a batch
  let changes := delta a b
  let ys ← lookup b (demand changes extra)
  return ⟨b, changes, ys⟩

def publish (a : Archive) (r : Option Report) : Archive :=
  match r with
  | some report => report.checkpoint
  | none => a

end Recompile.Review.Window
