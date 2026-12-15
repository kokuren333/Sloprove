import AxiomProofs.RecompilePool

open AxiomLang AxiomVM Recompile.Pool

namespace RecompilePoolTests

private def a := bits .skipY
private def b := bits .skipX
private def dst := bits .direct
private def wrong := encodeCode ((code .skipY).set 8 (.load 0))

-- A swapped skip passes every tie and fails away from the diagonal.
example : runEncoded 4 10 (values 2 2) wrong = runEncoded 4 10 (values 2 2) a := rfl
example : runEncoded 4 10 (values 2 1) wrong = some (.inl (.ok (.int 3))) := rfl
example : recompile 4 10 wrong = none := rfl
example : recompile 4 10 a = some (dst,6) := rfl
example : recompile 4 12 b = some (dst,8) := rfl
example : recompile 3 10 a = none := rfl
example : recompile 4 9 b = none := rfl
example : runEncoded 3 10 (values 1 2) a = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 3 6 (values 1 2) dst = some (.inl (.ok (.int 2))) := rfl
example : runEncoded 2 6 (values 1 2) dst = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 4 9 (values 2 1) b = some (.inr ()) := rfl
example : runEncoded 4 5 (values 2 1) dst = some (.inr ()) := rfl
example : runEncoded 4 10 [.int 0] b = some (.inl (.error .unboundVar)) := rfl
example : runEncoded 4 10 [.int 0,.nat 1] a = some (.inl (.error .typeMismatch)) := rfl

-- Shortened execution still exhausts fuel or traps in exactly the same tail.
example : exec 4 (values 1 2) 10 (code .skipY ++ [.add]) [] = .outOfFuel := rfl
example : exec 4 (values 1 2) 6 (code .direct ++ [.add]) [] = .outOfFuel := rfl
example : exec 4 (values 1 2) 11 (code .skipY ++ [.add]) [] = .trap .stackUnderflow := rfl
example : exec 4 (values 1 2) 7 (code .direct ++ [.add]) [] = .trap .stackUnderflow := rfl

#guard [dst, [], a.dropLast, b.dropLast, a ++ [false], b ++ [true], wrong,
  encodeCode (code .skipY ++ [.add])].all fun bs => (lift bs).isNone

private def samples : List Int :=
  [-16777216,-16777215,-8,-3,-2,-1,0,1,2,3,8,16777215,16777216]

private def report (l : Form) : IO Unit := do
  let some c := compile (source l) | throw (IO.userError "reference compile")
  let bs := encodeCode c
  let some (out,g) := recompile 4 13 bs | throw (IO.userError "rewrite")
  unless g == 9 && compile (source .direct) == decodeCode out do
    throw (IO.userError "emission")
  for i in [:bs.length] do
    let flipped := bs.set i (!bs[i]!)
    unless (recompile 4 13 flipped).isNone do throw (IO.userError "bit flip")
  let mut results := #[]
  for x in samples do
    for y in samples do
      let some (.inl (.ok (.int v))) := runEncoded 4 13 (values x y) bs
        | throw (IO.userError "baseline")
      let some (.inl (.ok (.int w))) := runEncoded 4 g (values x y) out
        | throw (IO.userError "candidate")
      unless v == w && v == pool x y && v == (source l).eval (inputs x y) do
        throw (IO.userError "mismatch")
      results := results.push v
  IO.println s!"[{bs.map Bool.toNat},{out.map Bool.toNat},{results.toList}]"

end RecompilePoolTests

def main : IO Unit := do
  RecompilePoolTests.report .skipY
  RecompilePoolTests.report .skipX
