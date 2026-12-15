import AxiomProofs.RecompilePreflight

open AxiomVM Recompile.Neural Recompile.Hosted Recompile.Hosted.Preflight

namespace RecompilePreflightTests

private def base : Policy := ⟨5,6,31,true,true,true,true,false⟩
private def old : Journal := [(-7,2)]
private def ref : Job := (bits 0 (.twin 3 (-2)),24)
private def dst : Job := (bits 0 (.single 1),13)

private def check (c : Policy) (j p : Job) (out : Option Receipt) (d s : Nat) : Bool :=
  Preflight.run c 2 j p old false == (out,d,s) && dispatch c 2 j p old false == out

private def kept : Option Receipt := some ⟨(2,3) :: old,21⟩

#guard check base ref dst (some ⟨(2,3) :: old,10⟩) 21 31
#guard check {base with canRead := false} ref dst none 0 0
#guard check {base with canPublish := false} ref dst none 0 0
#guard check {base with slots := 4} ref dst none 0 0
#guard check base (ref.1,20) dst none 0 0
#guard check {base with magnitude := 5} ref dst none 21 10
#guard check {base with observeSteps := true} ref dst kept 21 21
#guard check {base with canRetry := false} ref dst kept 21 21
#guard check {base with allowance := 30} ref dst kept 21 21
#guard check base ref (dst.1,12) kept 21 21
#guard check base ref (dst.1.dropLast,13) kept 21 21
#guard check base ref (List.replicate 257 true,13) kept 21 21
#guard check base (ref.1 ++ [false],24) dst none 21 0
#guard check base (ref.1.dropLast,24) dst none 21 0
#guard check base (encodeCode (List.replicate 64 .add),24) dst none 21 0
#guard check base (List.replicate 256 true,24) dst none 1 0
#guard check base (List.replicate 257 true,24) dst none 0 0
#guard (parseOps 20 ref.1).1.isNone
#guard (walk base 2 1 [.add] []) == (none,1)
#guard (walk base 2 0 [.add] []) == (none,0)

private def render (out : Option Receipt) : String :=
  match out with
  | none => "null"
  | some o =>
    let rows := o.journal.map fun (v,k) => s!"[{v},{k}]"
    s!"[{o.spent},[{String.intercalate "," rows}]]"

private def report (t a b : Int) : IO Unit := do
  let some ops := compile (source t (.twin a b)) | throw (IO.userError "compile")
  let j : Job := (encodeCode ops,24)
  let some single := compile (source t (.single (a+b))) | throw (IO.userError "single")
  let p : Job := (encodeCode single,13)
  let mut rows := #[]
  for x in [-7,-1,0,2,7] do
    for m in [3,5,6,7,12,84,2000] do
      let c := {base with magnitude := m}
      for veto in [false,true] do
        let (out,d,s) := Preflight.run c x j p old veto
        unless out == dispatch c x j p old veto do throw (IO.userError "receipt")
        rows := rows.push s!"[{d},{s},{render out}]"
  IO.println s!"[{t},{a},{b},{j.1.map Bool.toNat},{p.1.map Bool.toNat},[{String.intercalate "," rows.toList}]]"

end RecompilePreflightTests

open RecompilePreflightTests

def main : IO Unit := do
  for (t,a,b) in [(0,3,-2),(0,3,3),(3,1,1),(-3,-3,2),(0,5,7),(0,152,0),
      (0,153,0),(38,0,0),(-1,0,0)] do
    report t a b
