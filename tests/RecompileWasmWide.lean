import AxiomProofs.RecompileWasmWide

open AxiomVM Recompile Recompile.Wasm

namespace RecompileWasmWideTests

private def policy : Contract := ⟨3, 20000, true, false⟩
private def wideSum := frame [65,255,63,65,1,106]
private def correct := frame [65,128,192,0]
private def wrong := frame [65,129,192,0]

-- 8191 + 1. A one-bit mutation is the same size and valid but yields 8193.
#guard Wasm.recompile policy 3 wideSum == none
#guard Wide.recompile policy 3 wideSum == some (correct, 1)
#guard Wide.run wrong == some 8193 && wrong.length == correct.length
#guard Wide.recompile policy 3 wideSum != some (wrong, 1)
#guard Wide.recompile policy 2 wideSum == none
#guard Wide.recompile {policy with maxStack := 1} 3 wideSum == none
#guard Wide.recompile {policy with observeSteps := true} 3 wideSum == none
#guard Wide.recompile {policy with allowReplacement := false} 3 wideSum == none

-- The intermediate 8193 breaches the limit even though 8192 fits.
private def peak := frame [65,255,63,65,2,106,65,127,106]
#guard Wide.run peak == some 8192
#guard Wide.recompile {policy with maxAbs := 8192} 5 peak == none
#guard Wide.recompile {policy with maxAbs := 8193} 5 peak == some (correct, 1)
#guard Wide.encode 1048576 == none && Wide.encode (-1048577) == none

private def controls : List Bytes :=
  [frame [65,128,128,0], frame [65,255,255,127], frame [65,128,128,192,0],
   frame [65,128,192,0,65,1,106], correct.set 27 7, correct.set 29 7,
   correct.set 0 1, correct.dropLast, correct ++ [0], frame [65,128,192,128]]

#guard controls.all fun b =>
  (Wide.run b).isNone && (Wide.lift b).isNone && (Wide.recompile policy 5 b).isNone

private def check (t : IntSum) (v : Int) (fuel : Nat) : IO Unit := do
  let some b := emit t | throw (IO.userError "source encoding")
  let some u := Wide.lift b | throw (IO.userError "source lift")
  let some code := compile t.source | throw (IO.userError "compile")
  let some (out, f) := Wide.recompile policy fuel b | throw (IO.userError "refused")
  let old := Wasm.recompile policy fuel b
  let expected := if -8192 ≤ v ∧ v < 8192 then some (out, f) else none
  unless old == expected && f == 4 && u.lower == code && Wide.run b == some v &&
      Wide.run out == some v && Wide.recompile policy f out == some (out, f) do
    throw (IO.userError "round trip or budget")
  match runEncoded policy.maxStack fuel [] (encodeCode code) with
  | some (.inl (.ok (.int x))) =>
    unless x == v && checkedSum policy (literal v 3) == some (v, 3) do
      throw (IO.userError "VM result")
  | _ => throw (IO.userError "VM failure")
  IO.println s!"[{b},{out},{old.isSome}]"

private def chain (x : Int) : IntSum :=
  (List.replicate 30 x).foldl (fun a y => .add a (.lit y)) (.lit x)

private def extremes : Contract := ⟨2,1048576,true,false⟩
private def minSource := chain (-8192)
#guard (body minSource).length == 123
#guard (emit (.add minSource (.lit 0))).isNone
#guard ((emit minSource).bind (Wide.recompile {extremes with maxAbs := 253951} 61)).isNone

end RecompileWasmWideTests

open RecompileWasmWideTests

def main : IO Unit := do
  check (.add (.add (.lit 5) (.lit (-8))) (.lit 1)) (-2) 8
  let points : List Int := [-8192,-129,-65,-64,-1,0,1,63,64,128,8191]
  for a in points do
    for b in points do
      check (.add (.add (.lit a) (.lit b)) (.lit (-1))) (a + b - 1) 8
      check (.add (.lit a) (.add (.lit b) (.lit (-1)))) (a + b - 1) 8
  check (chain 64) 1984 64
  for x in [(-8192 : Int),8191] do
    let some b := emit (chain x) | throw (IO.userError "largest source")
    let some (out, 1) := Wide.recompile extremes 61 b | throw (IO.userError "largest fold")
    unless Wide.run b == some (31*x) && Wide.run out == some (31*x) do
      throw (IO.userError "chain value")
    IO.println s!"[{b},{out}]"
  for v in [(-1048576 : Int),-8193,-8192,-65,-64,63,64,8191,8192,8193,1048575] do
    let some b := Wide.encode v | throw (IO.userError "literal")
    unless Wide.run b == some v && Wide.recompile extremes 1 b == some (b,1) do
      throw (IO.userError "literal replay")
    IO.println s!"{b}"
  for b in controls do IO.println s!"{b}"
