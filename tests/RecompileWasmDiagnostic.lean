import AxiomProofs.RecompileWasmDiagnostic

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide Recompile.Wasm.Wide.Diagnostic

namespace RecompileWasmDiagnosticTests

private def profile : Contract := ⟨3,20000,true,false⟩
private def shallow := frame [65,1,65,2,65,3,106,106,65,4,106]
private def deep := frame [65,1,65,2,65,3,65,4,106,106,106]
private def sub := frame [65,1,65,2,65,3,106,106,65,4,107]
private def large := frame [65,255,63,65,255,63,106,65,255,63,106]
private def cancel := frame [65,255,63,65,255,63,106,65,255,63,106,65,129,64,106]
private def wide := frame [65,128,192,0]
private def last := frame ([65,0] ++ (List.replicate 40 [65,0,106]).flatten)

private def tag : Except Refusal Request → String
  | .ok _ => "accepted"
  | .error .policy => "policy"
  | .error (.grammar .frame) => "frame"
  | .error (.grammar .tooLong) => "size"
  | .error (.grammar .syntax) => "syntax"
  | .error (.grammar (.unsupported n b)) => s!"opcode {n} {b}"
  | .error (.instruction n .fuel) => s!"fuel {n}"
  | .error (.instruction n (.trap .stackOverflow)) => s!"stack {n}"
  | .error (.instruction n (.magnitude a)) => s!"magnitude {n} {a}"
  | _ => "unexpected"

#guard (diagnose profile 81 shallow).toOption == some (frame [65,10],75)
#guard tag (diagnose profile 81 deep) == "stack 3"
#guard (diagnose {profile with maxStack := 4} 81 deep).toOption == some (frame [65,10],75)
#guard tag (diagnose profile 81 sub) == "opcode 10 107"
#guard tag (diagnose profile 81 large) == "magnitude 4 24573"
#guard tag (diagnose profile 81 cancel) == "magnitude 4 24573"
#guard tag (diagnose profile 3 deep) == "fuel 3"
#guard tag (diagnose profile 80 last) == "fuel 80"
#guard (diagnose profile 81 last).toOption == some (frame [65,0],1)
#guard (diagnose profile 81 wide).toOption == some (wide,81)
#guard tag (diagnose profile 81 (frame [65,107,65,235,0,107])) == "opcode 5 107"
#guard tag (diagnose profile 81 (frame [65,128,0])) == "syntax"
#guard tag (diagnose profile 81 (frame [65,128,192,0,65,1,106])) == "syntax"
#guard tag (diagnose profile 81 (frame [106])) == "syntax"
#guard tag (diagnose profile 81 (sub.set 29 1)) == "frame"
#guard tag (diagnose profile 81 shallow.dropLast) == "frame"
#guard tag (diagnose profile 81 (List.replicate 156 0)) == "size"
#guard tag (diagnose {profile with observeSteps := true} 81 sub) == "policy"
#guard tag (diagnose {profile with allowReplacement := false} 81 shallow) == "policy"

private def check (b : Bytes) (slots cap fuel : Nat) : IO Unit := do
  let c : Contract := ⟨slots,cap,true,false⟩
  let d := diagnose c fuel b
  unless d.toOption == Wide.recompile c fuel b && tag d != "unexpected" do
    throw (IO.userError "decision mismatch")
  if let .ok t := diagnoseLift b then
    unless compile t.source == some t.lower &&
        (diagnoseReplay c fuel t).toOption == replay c fuel t.lower [] do
      throw (IO.userError "source mismatch")
  let (out,f) := d.toOption.getD ([],0)
  IO.println s!"[{b},{slots},{cap},{fuel},\"{tag d}\",{out},{f}]"

end RecompileWasmDiagnosticTests

open RecompileWasmDiagnosticTests

def main : IO Unit := do
  for b in [shallow,deep,sub,large,cancel,wide] do
    for slots in [2,3,4] do
      for cap in [9,10,20000,24573] do
        for fuel in [0,3,6,7,81] do
          check b slots cap fuel
  for fuel in [80,81] do
    check last 2 0 fuel
