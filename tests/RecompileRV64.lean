import AxiomProofs.RecompileRV64

open Recompile Recompile.RV64
open Recompile.Wasm (Bytes)

namespace RecompileRV64Tests

private def zero : Mask := ⟨0,rfl⟩
private def ref := emit zero .pair
private def out := emit zero .single

example : ref = [147,5,0,0,51,37,181,0] := rfl
example : out = [19,37,5,0] := rfl
example : recompile ref false 5 = some (out,4) := rfl
example : recompile ref true 5 = some (ref,5) := rfl
example : recompile ref false 1 = none := rfl
example : recompile out true 0 = none := rfl
example : exec ref 1 2 100 = none := rfl
example : exec ref 2 2 100 = some (0,0,0) := rfl
example : exec out 1 2 100 = some (0,100,0) := rfl
-- Wrong extension of i32 -1 changes the result.
example : exec out 1 (word (-1)) 100 = some (1,100,0) := rfl
example : exec out 1 4294967295 100 = some (0,100,0) := rfl

private def bad : List Bytes :=
  [[], ref.dropLast, ref ++ [0], out ++ [0], ref.reverse, ref.set 6 165,
   ref.set 0 19, out.set 1 53, out.set 2 6, out.set 3 4, [19,37,245,251]]

#guard bad.all fun b => (lift b).isNone && (recompile b false 6).isNone

-- +64 and -65 are real instructions beyond the shared Mask domain.
example : exec (out.set 3 4) 1 63 0 = some (1,0,0) := rfl
example : exec [19,37,245,251] 1 (word (-65)) 0 = some (0,0,0) := rfl
example : exec (out.set 1 53) 1 0 0 = none := rfl

private def report (cut : Int) : IO Unit := do
  let some p := Mask.ofCut cut | throw (IO.userError "cut")
  let some code := AxiomVM.compile p.source | throw (IO.userError "source")
  let bs := AxiomVM.encodeCode code
  let some q := Mask.fromBits bs | throw (IO.userError "VM lift")
  let b := emit q .pair
  let some (dst,n) := recompile b false 5 | throw (IO.userError "RV lift")
  unless n == 4 && recompile dst false n == some (dst,n) &&
      recompile b true 5 == some (b,5) && recompile b false 1 == none do
    throw (IO.userError "contract")
  let mut values := #[]
  for x in [-2147483648,cut-1,cut,cut+1,2147483647] do
    let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 9 [.int x] bs
      | throw (IO.userError "VM exec")
    unless y == p.value x && Mask.run (p.emit .direct) x == some y &&
        exec b 5 (word x) 100 == some (word y,word cut,3) &&
        exec dst n (word x) 100 == some (word y,100,3) do
      throw (IO.userError "RV exec")
    values := values.push y
  IO.println s!"[{cut},{b},{dst},{values.toList}]"

end RecompileRV64Tests

def main : IO Unit := do
  for i in [:128] do RecompileRV64Tests.report ((i : Int) - 64)
