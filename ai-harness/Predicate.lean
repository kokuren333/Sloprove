import AxiomProofs.RecompileRV64

/-! Offline fixture only. Input is data on stdin, never Lean source. -/
open AxiomLang Recompile Recompile.RV64

namespace Predicate

def cuts : List Int := [-64, -23, -1, 0, 7, 12, 63]
def stream : List Int := [-2147483648, -1, 0, 6, 7, 8, 2147483647]

def shape (compact : Bool) : String × String :=
  if compact then ("1:i32->bool:x<", "") else ("1:i32->bool:lt(var(0),litInt(", "))")

def source (compact : Bool) (k : Int) : String :=
  let (pre, post) := shape compact
  pre ++ toString k ++ post

-- Exact round trip rules out alternate spellings, whitespace and extra terms.
def decode (compact : Bool) (s : String) : Option Raw := do
  guard (s.utf8ByteSize ≤ 48)
  let (pre, post) := shape compact
  let k ← ((s.drop pre.length).dropEnd post.length).toString.toInt?
  guard (-2147483648 ≤ k ∧ k < 2147483648 ∧ s = source compact k)
  return .lt (.var 0) (.litInt k)

-- Owned by this fixture. Bump independently of either source or plan syntax.
def currentPolicy : Nat := 2

structure Artifact where
  policy : Nat
  compact : Bool
  text : String
  pair : Wasm.Bytes
  single : Wasm.Bytes
deriving DecidableEq

-- Intent, liveness and both budgets are fixed outside the submitted data.
def prepare (intent : Int) (compact : Bool) (s : String) : Except String Artifact := do
  let some raw := decode compact s | throw "invalid"
  let some pred := expect .bool (infer [.int] raw) | throw "invalid"
  unless pred.erase = .lt (.var 0) (.litInt intent) do throw "intent"
  unless (Mask.ofCut intent).isSome do throw "mask"
  let app := Expr.ite pred (.litInt 1) (.litInt 0)
  let some code := AxiomVM.compile app | throw "compile"
  unless AxiomVM.budget app = some (6, 3) do throw "budget"
  let bits := AxiomVM.encodeCode code
  let some p := Mask.fromBits bits | throw "mask"
  unless p.cut = intent ∧ bits = p.bits do throw "mask"
  let pair := emit p .pair
  let some (single, 1) := recompile pair false 2 | throw "recompile"
  unless lift single = some (p, .single) do throw "lift"
  return ⟨currentPolicy, compact, s, pair, single⟩

private def runStream (intent : Int) (a : Artifact) : Option (List Nat) := do
  let some (p, .pair) := lift a.pair | none
  stream.mapM fun x => do
    guard (-2147483648 ≤ x ∧ x < 2147483648)
    let some (.inl (.ok (.int v))) := AxiomVM.runEncoded 3 6 [.int x] p.bits | none
    let some (b, t, 0) := exec a.pair 2 (word x) 100 | none
    let some (c, 100, 0) := exec a.single 1 (word x) 100 | none
    guard (v = (if x < intent then 1 else 0) ∧ t = word intent ∧ b = word v ∧ c = b)
    return c.toNat

-- Never refresh a stale artifact by rebuilding it under the current policy.
def replay (intent : Int) (a : Artifact) : Except String (Artifact × List Nat) := do
  unless a.policy = currentPolicy do throw "policy"
  unless (← prepare intent a.compact a.text) = a do throw "artifact"
  let some values := runStream intent a | throw "execution"
  return (a, values)

-- One private attempt and at most one independently checked reference.
def select (intent : Int) (prior : Artifact) (offer : Except String Artifact) :
    String × Except String (Artifact × List Nat) :=
  match offer.bind (replay intent) with
  | .error reason => (reason, replay intent prior)
  | .ok result => ("ok", .ok result)

#guard (expect .bool (infer [.int] (.lt (.var 0) (.litBool true)))).isNone
#guard (decode true "1:i32->bool:x<2147483648").isNone
#guard (decode false "1:i32->bool:lt(var(0),litInt(-2147483649))").isNone
#guard (decode true "1:i32->bool:x<-2147483648").isSome
#guard (decode true "1:i32->bool:x<2147483647").isSome
#guard (prepare 64 true (source true 64)).toOption.isNone
#guard (prepare (-65) true (source true (-65))).toOption.isNone
#guard show Bool from Id.run do
  let .ok prior := prepare 7 false (source false 7) | return false
  let (reason, .ok (kept, values)) := select 7 prior (prepare 7 true (source true 8)) | return false
  return reason == "intent" && kept == prior && values == [1,1,1,1,0,0,0] &&
    (replay 8 kept).toOption.isNone &&
    (replay 7 { kept with single := kept.single ++ [0] }).toOption.isNone &&
    (replay 7 { kept with pair := kept.pair ++ [0] }).toOption.isNone &&
    (replay 7 { kept with text := "2:i32->bool:x<7" }).toOption.isNone &&
    (replay 7 { kept with policy := currentPolicy + 1 }).toOption.isNone

-- Only the policy stamp changes between the fresh and stale copies.
def policyControls (s : String) : IO Unit := do
  let .ok offer := prepare 7 true s | throw (IO.userError "invalid control")
  let .ok prior := prepare 7 false (source false 7) | throw (IO.userError "no reference")
  let stale := { offer with policy := 1 }
  let stalePrior := { prior with policy := 1 }
  let report := fun (label : String) (result : Except String (Artifact × List Nat)) => do
    match result with
    | .error reason => IO.println s!"{label} refused {reason}"
    | .ok (a, values) =>
      IO.println s!"{label} published {a.policy} {a.compact} {a.pair} {a.single} {values}"
  let (status, fresh) := select 7 prior (.ok offer)
  report s!"current {status}" fresh
  report "alone" (replay 7 stale)
  let (status, recovered) := select 7 prior (.ok stale)
  report s!"retry {status}" recovered
  let (status, terminal) := select 7 stalePrior (.ok stale)
  report s!"terminal {status}" terminal

end Predicate

open Predicate in
def main (args : List String) : IO Unit := do
  let [style] := args | throw (IO.userError "missing format")
  let input ← IO.getStdin
  if style == "policy" then
    let some s := String.fromUTF8? (← input.read 49) | throw (IO.userError "invalid encoding")
    return ← policyControls s
  unless style == "compact" || style == "explicit" do throw (IO.userError "unknown format")
  let bytes ← input.read (7 * 49 + 1)
  let some batch := String.fromUTF8? bytes | throw (IO.userError "invalid encoding")
  let rows := batch.splitOn "\n"
  unless rows.length == cuts.length && bytes.size ≤ 7 * 49 do throw (IO.userError "bad batch")
  for k in cuts, s in rows do
    let .ok prior := prepare k false (source false k) | throw (IO.userError "no reference")
    let (status, .ok (selected, values)) := select k prior (prepare k (style == "compact") s)
      | throw (IO.userError "replay failed")
    IO.println s!"{status} {k} {selected.pair} {selected.single} {values}"
