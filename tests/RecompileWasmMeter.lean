import AxiomProofs.RecompileWasmMeter

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide

namespace RecompileWasmMeterTests

private def policy : Contract := ⟨41, 41, true, false⟩
private def one : Request := (frame [65, 1], 1)
private def two : Request := (frame [65, 2], 1)
private def sum : Request := (frame [65, 1, 65, 1, 106], 3)
private def peak : Request := (frame [65, 1, 65, 1, 106, 65, 127, 106], 5)
private def low : Contract := {policy with maxAbs := 1}

private def refused (c : Contract) (ref candidate : Request) (cost : Nat) : Bool :=
  !accepts c ref candidate && Meter.choose c ref candidate == (ref, cost)

#guard Meter.choose policy sum two == (two, 4)
#guard refused policy sum one 4 && refused policy sum (two.1, 2) 4
#guard refused policy sum (two.1, 0) 3 && refused policy (sum.1, 2) two 2
#guard refused policy (sum.1, 0) two 0 && refused policy one one 2
#guard refused policy (sum.1, 1) two 1
#guard refused low peak one 3 && refused low (peak.1, 3) one 3
#guard refused low sum two 3 && refused low (frame [65, 2], 1) one 1
#guard refused {policy with maxStack := 1} sum two 1
#guard refused {policy with allowReplacement := false} sum two 0
#guard refused {policy with observeSteps := true} sum two 0
#guard refused policy peak sum 0 && refused policy (List.replicate 156 0, 3) one 0
#guard refused policy (sum.1.dropLast, 3) two 0 && refused policy sum (frame [65,130,0], 1) 3
#guard refused policy sum (frame [106], 1) 3
#guard Meter.choose ⟨2,8192,true,false⟩ (frame [65,255,63,65,1,106], 3)
    (triple 8192, 1) == ((triple 8192, 1), 4)

private def chain (v : Int) (right : Bool) : Nat → IntSum
  | 0 => .lit v
  | n + 1 => if right then .add (.lit v) (chain v right n) else .add (chain v right n) (.lit v)

/-- On successful reference runs every stack scan completes. Count its
actual input length at each boundary including the singleton at exit. -/
private def baseline (slots : Nat) : List Instr → List Value → Option Nat
  | [], [.int _] => some 1
  | [], _ => none
  | i :: rest, s =>
    match step slots [] i s with
    | .error _ => none
    | .ok next => (baseline slots rest next).map (s.length + ·)

private def check (v : Int) (right : Bool) (adds : Nat) : IO Unit := do
  let t := chain v right adds
  let value := v * (adds + 1 : Nat)
  let fuel := 2 * adds + 1
  let some code := compile t.source | throw (IO.userError "compile")
  let some src := emit t | throw (IO.userError "source")
  let some dst := Wide.encode value | throw (IO.userError "output")
  let ref := (src, fuel)
  let candidate := (dst, 1)
  let some before := baseline policy.maxStack code [] | throw (IO.userError "baseline")
  let (chosen, cost) := Meter.choose policy ref candidate
  unless code == t.lower && monitor policy ref == some (value, 0) &&
      monitor policy candidate == some (value, 0) && chosen == candidate &&
      chosen == Wide.select policy ref candidate && Wide.recompile policy fuel src == some chosen &&
      cost == fuel + 1 && accepts policy ref candidate == (adds != 0) do
    throw (IO.userError "decision")
  match runEncoded policy.maxStack fuel [] (encodeCode code) with
  | some (.inl (.ok (.int x))) => unless x == value do throw (IO.userError "VM value")
  | _ => throw (IO.userError "VM refusal")
  IO.println s!"[{src},{chosen.1},{before+1},{cost}]"

end RecompileWasmMeterTests

open RecompileWasmMeterTests

def main : IO Unit := do
  for v in [(-1 : Int), 1] do
    for right in [false, true] do
      for adds in [:41] do
        check v right adds
  let full := frame ([65,192,0] ++ (List.replicate 40 [65,127]).flatten ++ List.replicate 40 106)
  let dst := frame [65,24]
  let c : Contract := ⟨41,64,true,false⟩
  unless full.length == 155 && Meter.choose c (full,81) (dst,1) == ((dst,1),82) &&
      refused policy (full,81) (dst,1) 1 && refused c (full ++ [0],81) (dst,1) 0 do
    throw (IO.userError "envelope boundary")
  for b in [full,dst,full ++ [0],peak.1,one.1,frame [65,130,0],frame [106]] do
    IO.println s!"{b}"
