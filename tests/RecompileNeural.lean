import AxiomProofs.RecompileNeural

open AxiomVM Recompile.Neural

namespace RecompileNeuralTests

private def ref := bits 0 (.twin 3 (-2))
private def dst := bits 0 (.single 1)

example : recompile 5 21 ref = some (dst,10) := rfl
example : recompile 5 20 ref = none := rfl
example : recompile 4 21 ref = none := rfl
example : runEncoded 5 20 [.int 1] ref = some (.inr ()) := rfl
example : runEncoded 4 21 [.int 1] ref = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 4 10 [.int 1] dst = some (.inl (.ok (.int 1))) := rfl
example : runEncoded 3 10 [.int 1] dst = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 4 9 [.int 1] dst = some (.inr ()) := rfl
example : runEncoded 5 21 [.nat 1] ref = some (.inl (.error .typeMismatch)) := rfl
example : runEncoded 5 21 [] ref = some (.inl (.error .unboundVar)) := rfl

-- A different second threshold agrees at zero but changes the next sample.
private def shifted := encodeCode (block 0 3 ++ block 1 (-2) ++ [.add])
example : runEncoded 5 21 [.int 0] shifted = runEncoded 5 21 [.int 0] ref := rfl
example : runEncoded 5 21 [.int 1] shifted = some (.inl (.ok (.int 3))) := rfl

private def bad : List (List Bool) :=
  [shifted, ref.dropLast, ref ++ encodeCode [.add], dst,
   encodeCode ((code 0 (.twin 3 (-2))).set 5 (.pushInt 1)),
   encodeCode ((code 0 (.twin 3 (-2))).set 20 .sub),
   ref.set 9 true, bits 37 (.twin 3 (-2))]

#guard (bits 37 (.twin 3 (-1))).length == 256
#guard (bits 37 (.twin 3 (-2))).length == 257
#guard recompile 5 21 (bits 37 (.twin 3 (-1))) == some (bits 37 (.single 2),10)
#guard bad.all fun bs => (lift bs).isNone && (recompile 5 21 bs).isNone

private def samples : List Int :=
  ((List.range 17).map fun (n : Nat) => (n : Int) - 8) ++ [5592405,5592406,5592407,16777217]

private def report (t a b : Int) : IO Unit := do
  let l := Layer.twin a b
  let some c := compile (source t l) | throw (IO.userError "compile twin")
  let bs := encodeCode c
  let some (out,g) := recompile 5 24 bs | throw (IO.userError "recompile")
  let some opt := compile (source t (.single (a+b))) | throw (IO.userError "compile single")
  unless g == 13 && out == encodeCode opt do throw (IO.userError "artifact")
  let mut values := #[]
  for x in samples do
    let some (.inl (.ok (.int v))) := runEncoded 5 24 [.int x] bs
      | throw (IO.userError "reference")
    let some (.inl (.ok (.int w))) := runEncoded 5 g [.int x] out
      | throw (IO.userError "replacement")
    unless v == w && v == (source t l).eval (.cons x .nil) &&
        scale 1 v == score l 1 (relu t x : Rat) do throw (IO.userError "score")
    values := values.push v
  IO.println s!"[{t},{a},{b},{bs.map Bool.toNat},{out.map Bool.toNat},{values.toList}]"

end RecompileNeuralTests

open RecompileNeuralTests

def main : IO Unit := do
  for t in [-3,0,2] do
    for i in [:9] do
      for j in [:9] do
        report t ((i : Int) - 4) ((j : Int) - 4)
