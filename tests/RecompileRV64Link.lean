import AxiomProofs.RecompileRV64Link

open Recompile Recompile.RV64 Recompile.RV64.Link
open Recompile.Wasm (Bytes)

namespace RecompileRV64LinkTests

private def zero : Mask := ⟨0,rfl⟩
private def pair := emit zero .pair
private def single := emit zero .single
private def readA1 : Bytes := [51,37,181,0]
private def reset : Bytes := [147,5,0,128] -- ADDI a1,x0,-2048
private def flipBit : Bytes := [19,37,21,0] -- SLTI a0,a0,1
private def forceOne : Bytes := [19,37,37,0]
private def live := readA1 ++ reset
private def erased := live ++ forceOne
private def full := (List.replicate 7 flipBit).flatten ++ [147,5,240,127]

-- Overwriting a1 is insufficient when a0 retains the read.
example : exec (pair ++ live) 4 0 100 = some (0,word (-2048),0) := rfl
example : exec (single ++ live) 3 0 100 = some (1,word (-2048),0) := rfl
example : link pair live 4 = some (pair ++ live,4) := rfl
example : link pair erased 5 = some (single ++ erased,4) := rfl
example : link single live 3 = some (single ++ live,3) := rfl
example : link pair [] 2 = some (pair,2) := rfl
example : link pair reset 2 = none := rfl
example : link pair [] 1 = none := rfl
example : link pair full 10 = some (single ++ full,9) := rfl
example : link pair full 9 = none := rfl
example : link pair (full ++ [0]) 99 = none := rfl
example : link pair (full ++ reset) 11 = none := rfl
example : link pair (reset ++ [19,53,5,0]) 4 = none := rfl
example : link pair (reset ++ [51,37,181]) 4 = none := rfl
example : link pair (reset ++ [103,128,0,0]) 4 = none := rfl
example : link (pair.set 6 165) reset 3 = none := rfl

-- Testing only scratch 0 and 1 would miss this dependence for both mask values.
private def hiddenRead := forceOne ++ live
example : exec hiddenRead 3 0 0 = exec hiddenRead 3 0 1 := rfl
example : exec hiddenRead 3 1 0 = exec hiddenRead 3 1 1 := rfl
example : exec hiddenRead 3 1 2 = some (1,word (-2048),0) := rfl
example : exec hiddenRead 3 1 1 = some (0,word (-2048),0) := rfl
example : inspect hiddenRead 3 = some false := rfl
example : link pair hiddenRead 5 = some (pair ++ hiddenRead,5) := rfl

private def callers : List Bytes :=
  [[], reset, live, erased, flipBit ++ live ++ flipBit, full]

private def report (cut : Int) : IO Unit := do
  let some p := Mask.ofCut cut | throw (IO.userError "cut")
  let some ops := AxiomVM.compile p.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode ops
  let some q := Mask.fromBits bits | throw (IO.userError "lift")
  let block := emit q .pair
  for tail in callers do
    let fuel := 5 + tail.length / 4
    let some (out,n) := link block tail fuel | throw (IO.userError "link")
    unless (link block tail (fuel - 4)).isNone && n == out.length / 4 + 3 do
      throw (IO.userError "fuel")
    let mut values := #[]
    for x in [-2147483648,cut-1,cut,cut+1,2147483647] do
      let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 9 [.int x] bits
        | throw (IO.userError "VM")
      for t in [-1,1,100] do
        let some (a,s,3) := exec tail (fuel-2) (word y) (word cut)
          | throw (IO.userError "caller")
        unless exec (block ++ tail) fuel (word x) (word t) == some (a,s,3) &&
            exec out n (word x) (word t) == some (a,s,3) do
          throw (IO.userError "linked execution")
        values := values.push [a.toInt,s.toInt]
    IO.println s!"[{cut},{block ++ tail},{out},{n},{values.toList}]"

end RecompileRV64LinkTests

def main : IO Unit := do
  for k in [-64,-1,0,1,2,63] do RecompileRV64LinkTests.report k
