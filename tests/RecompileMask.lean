import AxiomProofs.RecompileMask

open AxiomVM Recompile Recompile.Mask
open Recompile.Wasm (Bytes)

namespace RecompileMaskTests

private def zero : Mask := ⟨0,rfl⟩
private def one : Mask := ⟨1,rfl⟩
private def ref := zero.emit .branch
private def out := zero.emit .direct

example : recompile ref = some out := rfl
example : check zero.bits out = some .equivalent := rfl
example : check zero.bits (one.emit .direct) = some (.different 0) := rfl
example : Mask.run out (-1) = some 1 := rfl
example : Mask.run out 0 = some 0 := rfl
example : Mask.run out 2147483648 = none := rfl
example : Mask.run out (-2147483649) = none := rfl
example : ofCut (-65) = none := rfl
example : ofCut 64 = none := rfl
example : runEncoded 2 6 [.int (-1)] zero.bits = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 3 5 [.int 0] zero.bits = some (.inr ()) := rfl
example : runEncoded 3 6 [.nat 0] zero.bits = some (.inl (.error .typeMismatch)) := rfl
example : runEncoded 3 6 [] zero.bits = some (.inl (.error .unboundVar)) := rfl

private def badBits : List (List Bool) :=
  [zero.bits.dropLast, zero.bits ++ encodeCode [.select], List.replicate 97 false,
   encodeCode (zero.code.set 0 (.load 1)), encodeCode (zero.code.set 1 (.pushInt 64)),
   encodeCode (zero.code.set 2 .eqNat), encodeCode (zero.code.set 3 (.pushInt 2))]

#guard badBits.all fun bs => (fromBits bs).isNone && (check bs out).isNone

-- Unsigned comparison, swapped arms and a padded zero are valid general Wasm.
private def rejected : List Bytes :=
  [ref.set 36 73, (ref.set 40 0).set 43 1,
   Mask.header ++ [10,1,8,0,32,0,65,128,0,72,11],
   ref.dropLast, ref ++ [0], ref.set 0 1, ref.set 28 16, ref.set 33 1,
   ref.set 44 0, out.set 35 128]

#guard rejected.all fun b =>
  (lift b).isNone && (recompile b).isNone && (Mask.run b 0).isNone && (check zero.bits b).isNone

private def inputs : List Int :=
  [-2147483648, -2147483647] ++ ((List.range 256).map fun (i : Nat) => (i : Int) - 128) ++
    [2147483646, 2147483647]

private def report (k : Int) : IO Unit := do
  let some p := ofCut k | throw (IO.userError "cut")
  let some c := compile p.source | throw (IO.userError "compile")
  let bs := encodeCode c
  let some q := fromBits bs | throw (IO.userError "lift VM")
  let b := q.emit .branch
  let some dst := recompile b | throw (IO.userError "recompile")
  unless check bs b == some .equivalent && check bs dst == some .equivalent &&
      recompile dst == some dst do throw (IO.userError "cross-check")
  let some other := ofCut (if k = 63 then -64 else k + 1) | throw (IO.userError "neighbor")
  let some (.different witness) := check bs (other.emit .direct)
    | throw (IO.userError "undetected mismatch")
  let mut values := #[]
  for x in inputs do
    let some (.inl (.ok (.int v))) := runEncoded 3 6 [.int x] bs
      | throw (IO.userError "VM")
    unless v == p.value x && Mask.run b x == some v && Mask.run dst x == some v do
      throw (IO.userError "execution")
    values := values.push v
  IO.println s!"[{k},{bs.map Bool.toNat},{b},{dst},{values.toList},{witness}]"

end RecompileMaskTests

open RecompileMaskTests

def main : IO Unit := do
  for i in [:128] do report ((i : Int) - 64)
  IO.println s!"{rejected}"
