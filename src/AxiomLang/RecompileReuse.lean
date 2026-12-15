import AxiomLang.RecompilePreflight

/-! # One private hosted admission entry, scoped to this pure interpreter -/

open Recompile.Neural Recompile.Hosted.Preflight

namespace Recompile.Hosted.Reuse

deriving instance DecidableEq for Policy

structure Request where
  policy : Policy
  input : Int
  src : Job
  dst : Job
deriving DecidableEq

structure Plan where
  threshold : Int
  left : Int
  right : Int
  replace : Bool

/-- Split preflight from execution. No journal or veto is available yet. -/
def prepare (q : Request) : Option Plan × Nat × Nat :=
  let ⟨c,x,j,p⟩ := q
  if c.canRead ∧ c.canPublish ∧ 21 ≤ c.allowance ∧ 5 ≤ c.slots ∧ 21 ≤ j.2 then
    if x.natAbs ≤ c.magnitude then
      let parsed := scan j.1
      match parsed.1 with
      | none => (none, parsed.2, 0)
      | some (t,a,b) =>
        let base := walk c x j.2 (code t (.twin a b)) []
        match base.1 with
        | none => (none, parsed.2, base.2)
        | some r =>
          let trial := offer c x j.2 p r (code t (.single (a+b)))
          (some ⟨t,a,b,trial.1⟩, parsed.2, base.2 + trial.2)
    else (none, 0, 0)
  else (none, 0, 0)

/-- Only positive replacement decisions may persist. The proof is internal
to Lean. There is no import path for serialized or external entries. -/
structure Entry where
  key : Request
  plan : Plan
  checked : (prepare key).1 = some plan
  accepted : plan.replace = true

def save (q : Request) (result : Option Plan) (h : (prepare q).1 = result) : Option Entry :=
  match result with
  | none => none
  | some plan => if ok : plan.replace then some ⟨q,plan,h,ok⟩ else none

/-- Execute the selected code anew, with the current snapshot and late veto. -/
def finish (q : Request) (old : Journal) (veto : Bool) (plan : Plan) : Option Receipt :=
  let ⟨c,x,j,p⟩ := q
  let ⟨t,a,b,replace⟩ := plan
  let src := code t (.twin a b)
  if replace then do
    let staged ← execute c x p.2 (code t (.single (a+b))) ⟨old,0⟩
    if veto then execute c x j.2 src { staged with journal := old } else some staged
  else execute c x j.2 src ⟨old,0⟩

structure Report where
  receipt : Option Receipt
  next : Option Entry
  decodes : Nat
  simulations : Nat
  hit : Bool

def cold (q : Request) (old : Journal) (veto : Bool) : Report :=
  let checked := prepare q
  ⟨checked.1.bind (finish q old veto), save q checked.1 rfl, checked.2.1, checked.2.2, false⟩

/-- Check rights before comparing inputs. A miss replaces or clears the slot. -/
def run (slot : Option Entry) (q : Request) (old : Journal) (veto : Bool) : Report :=
  match slot with
  | none => cold q old veto
  | some e =>
    if q.policy.canRead ∧ q.policy.canPublish ∧ q = e.key then
      ⟨finish q old veto e.plan, slot, 0, 0, true⟩
    else cold q old veto

end Recompile.Hosted.Reuse
