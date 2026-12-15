import AxiomProofs.RecompileFactor

open AxiomLang AxiomVM Recompile.Factor

namespace RecompileFactorTests

private def ref (p : Factors) := bits (.dense (expand p))
private def opt (p : Factors) := bits (.shared p)
private def p : Factors := ⟨1,-1,2⟩
private def i : Input := ⟨1,1,1,1⟩

-- Both results are zero. Only the shared intermediate 2*1+1 exceeds two.
example : runEncoded 4 19 (values i) (ref p) = some (.inl (.ok (.int 0))) := rfl
example : runEncoded 3 13 (values i) (opt p) = some (.inl (.ok (.int 0))) := rfl
example : checkSteps 4 2 (values i) 19 (code (.dense (expand p))) [] = true := rfl
example : recompile 4 19 2 i (ref p) = none := rfl
example : recompile 4 19 3 i (ref p) = some (opt p,13) := rfl

-- Conversely the second row can exceed the cap even with zero input.
private def q : Factors := ⟨2,0,-2⟩
private def zero : Input := ⟨0,0,0,0⟩
example : checkSteps 4 2 (values zero) 13 (code (.shared q)) [] = true := rfl
example : recompile 4 19 2 zero (ref q) = none := rfl
example : recompile 4 19 4 zero (ref q) = some (opt q,13) := rfl

example : recompile 3 19 4 i (ref p) = none := rfl
example : recompile 4 18 4 i (ref p) = none := rfl
example : runEncoded 3 19 (values i) (ref p) = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 2 13 (values i) (opt p) = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 4 18 (values i) (ref p) = some (.inr ()) := rfl
example : runEncoded 4 12 (values i) (opt p) = some (.inr ()) := rfl
example : runEncoded 4 19 [] (ref p) = some (.inl (.error .unboundVar)) := rfl
example : runEncoded 4 19 [.int 0,.int 0,.nat 0,.int 0] (ref p) =
    some (.inl (.error .typeMismatch)) := rfl

-- The fourth coefficient disagrees only away from the sample at zero.
private def nearMiss := bits (.dense ⟨1,-1,2,-1⟩)
example : runEncoded 4 19 (values zero) nearMiss = runEncoded 4 19 (values zero) (ref p) := rfl
example : runEncoded 4 19 (values i) nearMiss = some (.inl (.ok (.int 1))) := rfl

private def bad : List (List Bool) :=
  [nearMiss, bits (.dense ⟨2,4,3,6⟩), ref ⟨0,0,1⟩, opt p,
   (ref p).dropLast, ref p ++ encodeCode [.add],
   encodeCode ((code (.dense (expand p))).set 16 (.load 0)),
   (ref ⟨0,1,2⟩).set 11 true, ref ⟨1,0,155⟩]

#guard (ref ⟨1,0,154⟩).length == 256
#guard (ref ⟨1,0,155⟩).length == 257
#guard recompile 4 19 154 zero (ref ⟨1,0,154⟩) == some (opt ⟨1,0,154⟩,13)
#guard bad.all fun bs => (lift bs).isNone && (recompile 4 19 500 zero bs).isNone

private def grid : List Input := Id.run do
  let mut cases := []
  let small : List Int := [-1,0,1]
  for x in small do
    for z in small do
      for y in small do
        for w in small do
          cases := Input.mk x z y w :: cases
  return cases.reverse ++ [⟨1,1,16777216,1⟩,⟨16777216,1,1,2⟩,⟨5592407,-1,3,0⟩,
    ⟨1,-2,0,-3⟩,⟨-1,3,-2,1⟩,⟨16777215,-8388607,1,2⟩]

private def report (u : Factors) : IO Unit := do
  let l := Layer.dense (expand u)
  let some c := compile (source l) | throw (IO.userError "dense")
  let bs := encodeCode c
  let some d := compile (source (.shared u)) | throw (IO.userError "shared")
  let out := encodeCode d
  let mut results := #[]
  for j in grid do
    unless recompile 4 22 1000000000 j bs == some (out,16) do
      throw (IO.userError "rewrite")
    let some (.inl (.ok (.int v))) := runEncoded 4 22 (values j) bs
      | throw (IO.userError "reference")
    let some (.inl (.ok (.int w))) := runEncoded 4 16 (values j) out
      | throw (IO.userError "replacement")
    unless v == w && v == (source l).eval (inputs j) && v == score (expand u) j do
      throw (IO.userError "score")
    let admitted := (recompile 4 22 4 j bs).isSome
    results := results.push [v, (admitted.toNat : Int)]
  IO.println s!"[{u.a},{u.b},{u.k},{bs.map Bool.toNat},{out.map Bool.toNat},{results.toList}]"

end RecompileFactorTests

open RecompileFactorTests

def main : IO Unit := do
  let weights : List Int := [-2,-1,0,1,2]
  for a in weights do
    for b in weights do
      if a != 0 || b != 0 then
        for k in weights do report ⟨a,b,k⟩
