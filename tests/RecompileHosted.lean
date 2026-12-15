import AxiomProofs.RecompileHosted

open AxiomVM Recompile.Neural Recompile.Hosted

namespace RecompileHostedTests

private def policy : Policy := ⟨5,6,31,true,true,true,true,false⟩
private def old : Journal := [(-7,2),(5,0)]
private def ref : Job := (bits 0 (.twin 3 (-2)),24)
private def dst : Job := (bits 0 (.single 1),13)

private def check (c : Policy) (j p : Job) (x : Int) (veto : Bool) (n : Nat) : Bool :=
  dispatch c x j p old veto == some ⟨(x,3) :: old,n⟩

#guard check policy ref dst 2 false 10
#guard check policy ref dst 2 true 31
#guard check {policy with allowance := 30} ref dst 2 false 21
#guard check {policy with canReplace := false} ref dst 2 true 21
#guard check {policy with canRetry := false} ref dst 2 false 21
#guard check {policy with observeSteps := true} ref dst 2 false 21
#guard check policy ref (dst.1,12) 2 false 21
#guard check policy ref (dst.1.dropLast,13) 2 false 21
#guard check policy ref (List.replicate 257 false,13) 2 false 21
-- A proposal agreeing at this sample still changes the function.
#guard check policy ref (bits 0 (.single 2),13) 0 false 21

#guard [{policy with allowance := 20}, {policy with canRead := false},
  {policy with canPublish := false}, {policy with slots := 4},
  {policy with magnitude := 5}].all fun c => (dispatch c 2 ref dst old false).isNone
#guard [ (ref.1,20), (ref.1.dropLast,24), (encodeCode [.load 1],24),
  (bits 37 (.twin 3 (-2)),24) ].all fun j => (dispatch policy 2 j dst old true).isNone

-- Both traps and exhaustion are observable in the underlying VM.
example : runEncoded 4 24 [.int 2] ref.1 = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 5 20 [.int 2] ref.1 = some (.inr ()) := rfl
example : runEncoded 5 24 [.int 2] ref.1 = runEncoded 5 13 [.int 2] dst.1 := rfl

-- The eager subtraction reaches -6 even though select returns zero.
#guard (dispatch {policy with magnitude := 3} (-3) (bits 3 (.twin 1 1),24)
  (bits 3 (.single 2),13) old false).isNone
-- Only the merged constant exceeds three, at a zero activation.
#guard check {policy with magnitude := 3} (bits 0 (.twin 3 3),24)
  (bits 0 (.single 6),13) 0 false 21

private def render (out : Option Receipt) : String :=
  match out with
  | none => "null"
  | some o =>
    let rows := o.journal.map fun (v,k) => s!"[{v},{k}]"
    s!"[{o.spent},[{String.intercalate "," rows}]]"

private def report (t a b : Int) : IO Unit := do
  let some ops := compile (source t (.twin a b)) | throw (IO.userError "compile")
  let j : Job := (encodeCode ops,24)
  let some p := recompile 5 j.2 j.1 | throw (IO.userError "lift")
  let mut rows := #[]
  for x in [-3,-1,0,1,2,3] do
    for m in [3,5,6,12,36] do
      for n in [20,21,30,31] do
        let c := {policy with magnitude := m, allowance := n}
        for veto in [false,true] do
          rows := rows.push (render (dispatch c x j p old veto))
  IO.println s!"[{t},{a},{b},{j.1.map Bool.toNat},{p.1.map Bool.toNat},[{String.intercalate "," rows.toList}]]"

end RecompileHostedTests

open RecompileHostedTests

def main : IO Unit := do
  for t in [-3,0,3] do
    for a in [-3,0,3] do
      for b in [-2,0,3] do
        report t a b
