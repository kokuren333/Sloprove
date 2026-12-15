import AxiomProofs.RecompilePoolHosted

open AxiomLang AxiomVM Recompile.Pool Recompile.PoolHosted
open Recompile.Hosted (Policy Job Journal Receipt)

namespace RecompilePoolHostedTests

private def policy (cap reserve : Nat) : Policy := ⟨4,cap,reserve,true,true,true,true,false⟩
private def c := policy 3 16
private def old : Journal := [(-7,2),(5,0)]
private def dst : Job := (bits .direct,6)

private def check (l : Form) : Bool :=
  let j := (bits l,10)
  let call := fun conf p veto => dispatch conf 3 1 j p old veto
  let result := fun n => some (Receipt.mk ((3,0) :: old) n)
  call c dst false == result 6 &&
  call c dst true == result 16 &&
  call (policy 3 15) dst false == result 10 &&
  call (policy 3 9) dst true == none &&
  call {c with slots := 3} dst false == none &&
  call {c with canRead := false} dst false == none &&
  call {c with canPublish := false} dst false == none &&
  call {c with canReplace := false} dst false == result 10 &&
  call {c with canRetry := false} dst false == result 10 &&
  call {c with observeSteps := true} dst true == result 10 &&
  call c (dst.1,5) false == result 10 &&
  call c (dst.1,7) true == result 10 &&
  call c (dst.1.dropLast,6) true == result 10 &&
  call c (dst.1 ++ [false],6) false == result 10 &&
  call c (encodeCode [.pushInt 3],6) false == result 10 &&
  dispatch c 3 1 (j.1,9) dst old false == none &&
  dispatch c 3 1 (j.1.dropLast,10) dst old false == none &&
  dispatch c 3 1 (j.1 ++ [true],10) dst old true == none

#guard check .skipX && check .skipY

-- Prefix seven contains the unselected difference in both orientations.
example : exec 4 (values (-8) 8) 10 ((code .skipY).take 7) [] =
    .cont [.int (-16),.int 0,.bool true] 3 := rfl
example : exec 4 (values 8 (-8)) 10 ((code .skipX).take 7) [] =
    .cont [.int (-16),.int 0,.bool true] 3 := rfl

private def discarded (l : Form) (x y : Int) : Bool :=
  let j := (bits l,10)
  probe (policy 8 16) x y .direct 6 &&
  (dispatch (policy 8 16) x y j dst old false).isNone &&
  eligible (policy 16 16) x y j dst &&
  dispatch (policy 16 16) x y j dst old true == some ⟨(8,0) :: old,16⟩

#guard discarded .skipY (-8) 8 && discarded .skipX 8 (-8)

private def json : Option Receipt → String
  | none => "null"
  | some r => s!"[{r.spent},{r.journal.map fun (v,k) => [v,Int.ofNat k]}]"

private def report (l : Form) : IO Unit := do
  let some ops := compile (source l) | throw (IO.userError "compile")
  let j : Job := (encodeCode ops,13)
  let some p := recompile 4 j.2 j.1 | throw (IO.userError "recompile")
  let samples : List Int := [-8,-1,0,1,3,8]
  let mut rows := #[]
  for x in samples do
    for y in samples do
      for cap in [0,3,8,15,16] do
        for reserve in [9,10,15,16] do
          for veto in [false,true] do
            let conf := policy cap reserve
            let reply := dispatch conf x y j p old veto
            rows := rows.push (json reply)
  IO.println s!"[{j.1.map Bool.toNat},{p.1.map Bool.toNat},{p.2},[{String.intercalate "," rows.toList}]]"

end RecompilePoolHostedTests

def main : IO Unit := do
  RecompilePoolHostedTests.report .skipY
  RecompilePoolHostedTests.report .skipX
