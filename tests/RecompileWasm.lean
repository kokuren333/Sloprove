import AxiomProofs.RecompileWasm

open AxiomVM Recompile Recompile.Wasm

namespace RecompileWasmTests

private def policy : Contract := ⟨3, 20000, true, false⟩

private def term : IntSum := .add (.add (.lit 5) (.lit (-8))) (.lit 1)
private def original : Bytes :=
  [0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,2,1,0,7,5,1,1,102,0,0,10,
   12,1,10,0,65,5,65,120,106,65,1,106,11]
private def folded : Bytes :=
  [0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,2,1,0,7,5,1,1,102,0,0,10,
   6,1,4,0,65,126,11]

example : compile term.source = some term.lower := rfl
example : emit term = some original := rfl
example : lift original = some term := rfl
example : recompile policy 8 original = some (folded, 4) := rfl
example : recompile policy 4 original = none := rfl
example : recompile { policy with maxStack := 1 } 8 original = none := rfl
example : recompile { policy with observeSteps := true } 8 original = none := rfl
example : recompile { policy with allowReplacement := false } 8 original = none := rfl
example : recompile policy 4 folded = some (folded, 4) := rfl

-- 63 + 1 - 1 peaks at 64. Reassociating avoids that peak but needs a third slot.
private def leftPeak := frame [65,63,65,1,106,65,127,106]
private def rightPeak := frame [65,63,65,1,65,127,106,106]
#guard Wasm.run leftPeak == some 63
example : recompile ⟨3,63,true,false⟩ 5 leftPeak = none := rfl
example : recompile ⟨2,64,true,false⟩ 5 leftPeak = some (frame [65,63], 1) := rfl
example : recompile ⟨2,63,true,false⟩ 5 rightPeak = none := rfl
example : recompile ⟨3,63,true,false⟩ 5 rightPeak = some (frame [65,63], 1) := rfl

example : emit (.lit 8192) = none := rfl
example : emit (.lit (-8193)) = none := rfl
example : add32 2147483647 1 = -2147483648 := rfl
example : add32 (-2147483648) (-1) = 2147483647 := rfl

private def chain (xs : List Int) : IntSum :=
  xs.foldl (fun t x => .add t (.lit x)) (.lit 64)
private def largest := chain (List.replicate 30 64)
private def beyond := chain (List.replicate 28 64 ++ [0,0,0])
#guard (body largest).length == 123 && (emit largest).map List.length == some 155
#guard (body beyond).length == 124 && (emit beyond).isNone

-- Some controls are valid general WebAssembly. All are outside this grammar.
private def rejected : List Bytes :=
  [frame [65,128,0], frame [65,128,192,0], frame [65,5,65,3,107],
   folded.set 0 1, folded.set 27 5, folded.set 29 5, folded.dropLast,
   folded ++ [0], frame [106], frame [65,0,65,1], frame [65,128,128]]

#guard rejected.all fun b => (lift b).isNone && (recompile policy 8 b).isNone

private def values : List Int := [-8192,-129,-65,-64,-1,0,1,63,64,128,8191]

private def check (t : IntSum) (expected : Int) (fuel : Nat) : IO Unit := do
  let some code := compile t.source | throw (IO.userError "compile")
  let some b := emit t | throw (IO.userError "emit")
  let some u := lift b | throw (IO.userError "lift")
  unless u.lower == code && Wasm.run b == some expected do
    throw (IO.userError "source mismatch")
  let bits := encodeCode code
  match runEncoded policy.maxStack fuel [] bits with
  | some (.inl (.ok (.int x))) =>
    unless x == expected do throw (IO.userError "VM result")
  | _ => throw (IO.userError "VM failure")
  let replacement := recompile policy fuel b
  if -8192 ≤ expected ∧ expected < 8192 then
    let some (out, f) := replacement | throw (IO.userError "missing replacement")
    unless f == 4 && Wasm.run out == some expected &&
        optimizeAll policy.maxStack fuel bits == some (literal expected 3) do
      throw (IO.userError "replacement mismatch")
    IO.println s!"[{b}, {out}]"
  else
    unless replacement.isNone do throw (IO.userError "unrepresentable result")
    IO.println s!"[{b}, null]"

end RecompileWasmTests

open RecompileWasmTests

-- JSON lines for independent byte comparison and engine execution.
def main : IO Unit := do
  check term (-2) 8
  for a in values do
    for b in values do
      check (.add (.add (.lit a) (.lit b)) (.lit (-1))) (a + b - 1) 8
      check (.add (.lit a) (.add (.lit b) (.lit (-1)))) (a + b - 1) 8
  check largest 1984 64
  for bytes in rejected do
    IO.println s!"[{bytes}, null]"
