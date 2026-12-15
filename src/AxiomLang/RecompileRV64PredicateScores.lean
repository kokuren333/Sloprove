import AxiomLang.RecompileRV64PredicateCountReplay

/-! Two serialized jobs per offline replay. Only the compact source comes
from the proposer. The caller owns both batches and the last score pair. -/
open Recompile.Wasm (Bytes)
open Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace Recompile.RV64.Predicate.CountReplay.Learning

structure Request where
  source : Bytes
  left : Batch
  right : Batch

structure Scores where
  left : Fin 16
  right : Fin 16
deriving DecidableEq, Repr

def cold : Scores := ⟨0,0⟩

def choose (s : Fin 16) : Mode := if s.val ≤ 11 then .rolling else .compact

/-- Each job starts at zero on one stream. Reject backward, repeated,
wrapped and unsupported starts. Check actual overlap separately in mixedDraft. -/
def gaps (stream : UInt8) (prev : Nat) : List Frame → Option Nat
  | [] => some 0
  | f :: fs => do
    let pos := f.window.cursor.toNat
    guard (f.window.stream = stream ∧ prev < pos ∧ pos ≤ prev + 3)
    let tail ← gaps stream pos fs
    return (pos - prev - 1) + tail

def score : List Frame → Option (Fin 16)
  | [] => none
  | f :: fs => do
    guard (f.window.cursor = 0)
    let n ← gaps f.window.stream 0 fs
    if h : n ≤ fs.length ∧ n < 16 then some ⟨n,h.2⟩ else none

structure Prepared where
  left : List Trial
  right : List Trial
  candidate : Scores

/-- Both bounded preflights precede scoring. Scores are private until
completion, including when the second job is never dispatched. -/
def preparePair (q : Request) : Option Prepared := do
  let xs ← preflight q.source q.left
  let ys ← preflight q.source q.right
  let a ← score q.left.frames
  let b ← score q.right.frames
  return ⟨xs,ys,⟨a,b⟩⟩

structure Audit where
  left : Run
  right : Option Run
  update : Option Scores

def execute (a b : Mode) (p : Prepared) : Audit :=
  let x := run a none (p.left.map Command.submit)
  if x.stopped then ⟨x,none,none⟩ else
    let y := run b none (p.right.map Command.submit)
    ⟨x,some y,if y.stopped then none else some p.candidate⟩

/-- Only the returned scores survive. The optional audit distinguishes a
denial from an executed prefix, and never seeds the next invocation. -/
def step (old : Scores) (q : Request) : Scores × Option Audit :=
  match preparePair q with
  | none => (old,none)
  | some p =>
    let r := execute (choose old.left) (choose old.right) p
    (r.update.getD old,some r)

structure Tariff where
  base : Prices
  shape : Nat
  selectPair : Nat
  trainPair : Nat
  publishPair : Nat

/-- Both policies validate the same shapes. Charge private score preparation
even on terminal failure. Only learning selects and retains preferences. -/
def training (t : Tariff) (r : Audit) :=
  t.selectPair + t.trainPair + (if r.update.isSome then t.publishPair else 0)

def work (t : Tariff) (a b : Mode) (r : Audit) :=
  scans t.base.rates a r.left + ((r.right.map (scans t.base.rates b)).getD 0)

/-- For admitted requests only. The second preflight is paid even on
first-job failure. Setup, dispatch and recovery apply to reached work. -/
def cost (t : Tariff) (q : Request) (a b : Mode) (r : Audit) :=
  2 * t.base.source + (t.base.frame + t.shape) * (q.left.frames.length + q.right.frames.length) +
    total t.base.rates a r.left + (r.right.map (total t.base.rates b)).getD 0

end Recompile.RV64.Predicate.CountReplay.Learning
