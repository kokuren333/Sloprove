import AxiomLang.RecompileHosted

/-! # One bounded decode per hosted invocation

The two private counters measure decodeInstr calls and simulated step
calls. Neither counter supplies execution fuel or authorizes publication.
-/

open AxiomVM Recompile.Neural

namespace Recompile.Hosted.Preflight

/-- Count failed instruction attempts too. At quota zero, a nonempty
remainder is enough to reject without trying another tag. -/
def parseOps : Nat → List Bool → Option (List Instr) × Nat
  | _, [] => (some [], 0)
  | 0, _ :: _ => (none, 0)
  | n+1, b :: bs =>
    match decodeInstr (b :: bs) with
    | none => (none, 1)
    | some (i, rest) =>
      let tail := parseOps n rest
      (tail.1.map (i :: ·), tail.2 + 1)

def identify (ops : List Instr) : Option (Int × Int × Int) := do
  let (t,a,b) ← suggest ops
  guard (ops = code t (.twin a b))
  return (t,a,b)

def scan (bs : List Bool) : Option (Int × Int × Int) × Nat :=
  if (bs.take 257).length ≤ 256 then
    let parsed := parseOps 21 bs
    (parsed.1.bind identify, parsed.2)
  else (none, 0)

/-- Check every prefix, charging even a trapping step. -/
def walk (c : Policy) (x : Int) : Nat → List Instr → List Value → Option Reply × Nat
  | f, [], s => (probe c x f [] s, 0)
  | 0, _ :: _, _ => (none, 0)
  | f+1, i :: rest, s =>
    if fits c s then
      match step c.slots [.int x] i s with
      | .error _ => (none, 1)
      | .ok next =>
        let tail := walk c x f rest next
        (tail.1, tail.2 + 1)
    else (none, 0)

/-- Simulate the reconstructed replacement only after comparing
its entire encoding and fuel against the supplied job. -/
def offer (c : Policy) (x : Int) (fuel : Nat) (p : Job) (r : Reply)
    (dst : List Instr) : Bool × Nat :=
  if c.canReplace ∧ c.canRetry ∧ c.observeSteps = false ∧ 31 ≤ c.allowance then
    if (p.1.take 257).length ≤ 256 then
      if (encodeCode dst, fuel - 11) = p then
        let trial := walk c x p.2 dst []
        (decide (trial.1 = some r), trial.2)
      else (false, 0)
    else (false, 0)
  else (false, 0)

def execute (c : Policy) (x : Int) (f : Nat) (ops : List Instr)
    (snap : Receipt) : Option Receipt :=
  match exec c.slots [.int x] f ops [] with
  | .cont [.int v] k => some ⟨(v,k) :: snap.journal, snap.spent + (f - k)⟩
  | _ => none

def invoke (c : Policy) (x : Int) (f : Nat) (p : Job) (old : Journal) (veto : Bool)
    (t a b : Int) : Option Receipt × Nat :=
  let src := code t (.twin a b)
  let base := walk c x f src []
  match base.1 with
  | none => (none, base.2)
  | some r =>
    let dst := code t (.single (a+b))
    let trial := offer c x f p r dst
    let result := if trial.1 then do
        let staged ← execute c x p.2 dst ⟨old,0⟩
        if veto then execute c x f src { staged with journal := old } else some staged
      else execute c x f src ⟨old,0⟩
    (result, base.2 + trial.2)

/-- Entry for the isolated model. Only the receipt belongs to the
hosted observation. Do not expose diagnostic counts to the guest. -/
def run (c : Policy) (x : Int) (j p : Job) (old : Journal) (veto : Bool) :
    Option Receipt × Nat × Nat :=
  if c.canRead ∧ c.canPublish ∧ 21 ≤ c.allowance ∧ 5 ≤ c.slots ∧ 21 ≤ j.2 then
    if x.natAbs ≤ c.magnitude then
      let parsed := scan j.1
      match parsed.1 with
      | none => (none, parsed.2, 0)
      | some (t,a,b) =>
        let call := invoke c x j.2 p old veto t a b
        (call.1, parsed.2, call.2)
    else (none, 0, 0)
  else (none, 0, 0)

end Recompile.Hosted.Preflight
