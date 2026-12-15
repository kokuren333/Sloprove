import AxiomProofs.Recompile

open AxiomVM Recompile

namespace RecompileTests

private def sumBits := encodeCode [.pushInt 2, .pushInt (-5), .add]

example : optimize sumBits = some (encodeCode [.pushInt (-3)]) := rfl
example : runEncoded 2 3 [.bool true] sumBits = some (.inl (.ok (.int (-3)))) := rfl
example : (optimize sumBits).bind (runEncoded 1 1 [.bool true]) =
    some (.inl (.ok (.int (-3)))) := rfl

-- Below either source bound, folding can change the observed outcome.
example : runEncoded 1 3 [] sumBits = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 2 2 [] sumBits = some (.inr ()) := rfl

-- Cancellation emits canonical positive zero. A negative zero is malformed.
example : optimize (encodeCode [.pushInt (-1), .pushInt 1, .add]) =
    some [false, false, false, true, false, false] := rfl
example : optimize [false, false, false, true, true, false] = none := rfl

-- Distinguish a truncated suffix from a complete extra instruction.
example : optimize (sumBits ++ [true]) = none := rfl
example : optimize (sumBits ++ encodeCode [.load 0]) =
    some (sumBits ++ encodeCode [.load 0]) := rfl

example : (optimize (encodeCode [.pushNat 2, .pushNat 5, .add])).bind
    (runEncoded 2 3 []) = some (.inl (.error .typeMismatch)) := rfl

end RecompileTests
