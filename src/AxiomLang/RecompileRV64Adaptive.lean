import AxiomLang.RecompileRV64

/-! One fresh-call site. Only a positive decision survives, never a result. -/

open Recompile.Wasm (Bytes)

namespace Recompile.RV64.Adaptive

def mask : Mask := ⟨7, rfl⟩
def original := emit mask .pair
def target := emit mask .single

structure Request where
  source : Bytes
  live : Bool
  fuel : UInt8
  input : BitVec 32
  scratch : Reg
  offer : Option (Bytes × UInt8)
  checkCredit : Bool
  veto : Bool

/-- The caller owns every field except the proposed bytes and assigned fuel. -/
def fixture (x : BitVec 32) : Request :=
  ⟨original, false, 2, x, 100, some (target, 1), true, false⟩

def valid (q : Request) : Bool := decide (q.source = original ∧ q.fuel.toNat = 2)

def eligible (q : Request) : Bool :=
  valid q && !q.live && decide (q.offer = some (target, 1))

abbrev Result := Option (Reg × Reg × Nat)

/-- An unsupported source has no authorized fallback. -/
def reference (q : Request) : Result :=
  if valid q then exec q.source q.fuel.toNat (word q.input.toInt) q.scratch else none

def observe (live : Bool) (r : Result) : Result :=
  r.map fun (a,t,k) => (a, if live then t else 0, k)

/-- The single possible cache key is implicit in the type of the certificate. -/
inductive State where
  | cold
  | warm
  | hot (checked : recompile original false 2 = some (target, 1))

def State.count : State → Nat
  | .cold => 0
  | .warm => 1
  | .hot _ => 2

def State.ready : State → Bool
  | .hot _ => true
  | _ => false

inductive Work where
  | skip
  | check
  | reuse
deriving DecidableEq, Repr

structure Plan where
  next : State
  work : Work

/-- At most one fresh validation. A hit needs no validation credit. -/
def prepare (s : State) (q : Request) : Plan :=
  if key : eligible q then
    match s with
    | .cold => ⟨.warm, .skip⟩
    | .warm =>
      if q.checkCredit then
        if h : recompile q.source q.live q.fuel.toNat = some (target, 1) then
          ⟨.hot (by
            simp [eligible, valid] at key
            rw [key.1.1.1, key.1.2, key.1.1.2] at h
            exact h), .check⟩
        else ⟨.cold, .check⟩
      else ⟨.warm, .skip⟩
    | .hot h => ⟨.hot h, .reuse⟩
  else ⟨.cold, .skip⟩

structure Report where
  next : State
  work : Work
  rollback : Bool
  result : Result

/-- Cancel a staged decision before the only execution. -/
def step (s : State) (q : Request) : Report :=
  let p := prepare s q
  if q.veto then ⟨.cold, p.work, p.next.ready, reference q⟩
  else if p.next.ready then
    ⟨p.next, p.work, false, exec target 1 (word q.input.toInt) q.scratch⟩
  else ⟨p.next, p.work, false, reference q⟩

/-- Export only the fixed block used by a successful call, with its fuel. -/
def Report.block (r : Report) : Option (Bytes × Nat) :=
  if r.result.isSome then some (if r.next.ready then (target, 1) else (original, 2))
  else none

/-- Offline replay. Only the finite state crosses the call boundary. -/
def trace : State → List Request → List Report
  | _, [] => []
  | s, q :: qs =>
    let r := step s q
    r :: trace r.next qs

/-- Prices in a single chosen work unit. Setup is charged once per trace. -/
structure Prices where
  setup : Nat
  wordCost : Nat
  dispatch : Nat
  validation : Nat
  reuse : Nat
  recovery : Nat

def Prices.overhead (p : Prices) (r : Report) : Nat :=
  p.dispatch + (match r.work with
    | .skip => 0
    | .check => p.validation
    | .reuse => p.reuse) + (if r.rollback then p.recovery else 0)

def Prices.baseline (p : Prices) (qs : List Request) : Nat :=
  (qs.map fun q => if (reference q).isSome then 2 * p.wordCost else 0).sum

def Prices.total (p : Prices) (rs : List Report) : Nat :=
  p.setup + (rs.map (fun r => p.overhead r +
    if r.next.ready then p.wordCost else if r.result.isSome then 2 * p.wordCost else 0)).sum

end Recompile.RV64.Adaptive
