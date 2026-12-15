import AxiomProofs.RecompileReuse

open AxiomVM Recompile.Neural Recompile.Hosted Recompile.Hosted.Reuse

namespace RecompileReuseTests

private def policy : Policy := ⟨5,6,31,true,true,true,true,false⟩
private def q : Request := ⟨policy,2,(bits 0 (.twin 3 (-2)),24),(bits 0 (.single 1),13)⟩
private def slot := (Reuse.run none q [] false).next
private def old : Journal := [(-1,7)]
private def call (k : Request) := Reuse.run slot k old true

#guard (call q).hit && (call q).receipt == some ⟨(2,3) :: old,31⟩
#guard (call {q with input := 3}).receipt.isNone
#guard (call {q with policy := {policy with magnitude := 5}}).receipt.isNone
#guard (call {q with policy := {policy with canRead := false}}).next.isNone
#guard (call {q with policy := {policy with canRetry := false}}).receipt == some ⟨(2,3) :: old,21⟩
#guard (call {q with dst := (q.dst.1,12)}).next.isNone
#guard !(call {q with policy := {policy with magnitude := 7}}).hit

private def changes (base : Request) (other : Job) : List Request :=
  let ⟨c,x,j,p⟩ := base
  [{base with input := x+1}, {base with policy := {c with magnitude := c.magnitude-1}},
   {base with policy := {c with slots := 4}}, {base with policy := {c with allowance := 30}},
   {base with policy := {c with canRead := false}}, {base with policy := {c with canPublish := false}},
   {base with policy := {c with canReplace := false}}, {base with policy := {c with canRetry := false}},
   {base with policy := {c with observeSteps := true}},
   {base with src := (j.1,20)}, {base with dst := (p.1,12)},
   {base with src := (j.1.dropLast,24)}, {base with dst := (p.1.dropLast,13)},
   {base with src := (List.replicate 257 true,24)}, {base with dst := (List.replicate 257 true,13)},
   {base with src := other}, {base with dst := (bits 0 (.single 0),13)},
   {base with src := (j.1,25), dst := (p.1,14)}]

private def render (receipt : Option Receipt) : String :=
  match receipt with
  | none => "null"
  | some out =>
    let pairs := out.journal.map fun (v,k) => s!"[{v},{k}]"
    s!"[{out.spent},[{String.intercalate "," pairs}]]"

private def replay (t a b x : Int) (cap : Nat) : IO Unit := do
  let some ops := compile (source t (.twin a b)) | throw (IO.userError "compile")
  let j := (encodeCode ops,24)
  let some p := recompile 5 j.2 j.1 | throw (IO.userError "lift")
  let base : Request := ⟨{policy with magnitude := cap},x,j,p⟩
  let mut cache := none
  let mut rows := #[]
  for variant in changes base (bits t (.twin (a+1) (b-1)),24) do
    for (k,veto) in [(base,false),(base,true),(variant,false),(variant,true),(base,false)] do
      let snap : Journal := [(rows.size,7)]
      let out := Reuse.run cache k snap veto
      let (fresh,d,s) := Preflight.run k.policy k.input k.src k.dst snap veto
      unless out.receipt == fresh && fresh == dispatch k.policy k.input k.src k.dst snap veto do
        throw (IO.userError "receipt")
      let counts := [d,s,out.decodes,out.simulations,out.hit.toNat,out.next.isSome.toNat]
      rows := rows.push s!"[{counts},{render out.receipt}]"
      cache := out.next
  IO.println s!"[{t},{a},{b},{x},{cap},{j.1.map Bool.toNat},{p.1.map Bool.toNat},[{String.intercalate "," rows.toList}]]"

end RecompileReuseTests

open RecompileReuseTests

def main : IO Unit := do
  replay 0 3 (-2) 2 6
  replay 0 3 3 0 6
  replay (-1) 2 1 1 6
  replay 0 76 76 0 152
