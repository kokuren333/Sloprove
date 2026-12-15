import AxiomLang.RecompileRV64Predicate

/-! Single-entry result reuse for the pinned, pure signed predicate.
Only the caller threads the slot between admitted batches. -/

open Recompile.RV64.Adaptive
open Recompile.Wasm (Bytes)

namespace Recompile.RV64.Predicate

def resultBit (r : Reg × Reg × Nat) : Bool := r.1 == 1

/-- Both proofs erase. The witness records a completed compact call,
without retaining its request, scratch register or selector history. -/
inductive Memo where
  | empty
  | saved (key : BitVec 32) (bit : Bool)
      (checked : recompile original false 2 = some (target, 1))
      (computed : ∃ (s : State) (q : Request), q.input = key ∧
        (Adaptive.step s q).next = .hot checked ∧
        (Adaptive.step s q).result.map resultBit = some bit)

def Memo.selector : Memo → State
  | .empty => .warm
  | .saved _ _ checked _ => .hot checked

def Memo.lookup (m : Memo) (q : Request) : Option Bool :=
  if eligible q && !q.veto then
    match m with
    | .empty => none
    | .saved key bit _ _ => if q.input = key then some bit else none
  else none

/-- Only a successful compact execution can fill or replace the slot. -/
def remember (s : State) (q : Request) (r : Report) (hr : Adaptive.step s q = r) : Memo :=
  match hn : r.next, hb : r.result.map resultBit with
  | .hot checked, some bit => .saved q.input bit checked ⟨s,q,rfl,by rw [hr, hn],by rw [hr, hb]⟩
  | _, _ => .empty

inductive Route where
  | hit
  | single
  | pair
deriving DecidableEq, Repr

structure MemoEvent where
  result : Result
  route : Route
  work : Work
  veto : Bool

/-- Internal dispatch after whole-batch admission. A hit publishes a
masked observation directly. No raw scratch value or executable block. -/
def memoStep (m : Memo) (q : Request) : Memo × MemoEvent :=
  match m.lookup q with
  | some bit => (m, ⟨some (if bit then 1 else 0, 0, 0), .hit, .skip, false⟩)
  | none =>
    let r := Adaptive.step m.selector q
    (remember m.selector q r rfl, ⟨observe false r.result,
      if r.next.ready then .single else .pair, r.work, q.veto⟩)

def memoTrace (m : Memo) : List Request → Memo × List MemoEvent
  | [] => (m, [])
  | q :: qs =>
    let (n, e) := memoStep m q
    let (last, es) := memoTrace n qs
    (last, e :: es)

def memoReplay (m : Memo) (b : Bytes) (qs : List Request) :
    Memo × Option (List MemoEvent) :=
  if ready b qs then
    let (last, es) := memoTrace m qs
    (last, some es)
  else (m, none)

structure MemoPrices extends Prices where
  admission : Nat
  lookup : Nat
  storeBit : Nat
  invalidate : Nat

def MemoEvent.words (e : MemoEvent) : Nat :=
  match e.route with
  | .hit => 0
  | .single => 1
  | .pair => 2

/-- Shared admission, dispatch, publication and veto recovery. -/
def MemoPrices.common (p : MemoPrices) (es : List MemoEvent) : Nat :=
  p.admission + p.setup + es.length * p.dispatch + (es.filter (·.veto)).length * p.recovery

def MemoPrices.extra (p : MemoPrices) (e : MemoEvent) : Nat :=
  p.lookup + (match e.work with
    | .skip => 0
    | .check => p.validation
    | .reuse => p.reuse) +
    (if e.route = .single then p.storeBit else 0) +
    (if e.veto then p.invalidate else 0)

def MemoPrices.total (p : MemoPrices) (es : List MemoEvent) : Nat :=
  p.common es + (es.map p.extra).sum + (es.map MemoEvent.words).sum * p.wordCost

/-- Already checked fixed single, except a veto requires the pair. -/
def MemoPrices.fixed (p : MemoPrices) (es : List MemoEvent) : Nat :=
  p.common es + (es.length + (es.filter (·.veto)).length) * p.wordCost

end Recompile.RV64.Predicate
