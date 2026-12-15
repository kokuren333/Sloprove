import AxiomLang.RecompileRV64

/-! Offline release fixtures only. No proposal supplies executable code. -/
open Recompile Recompile.RV64
open Recompile.Wasm (Bytes)

namespace RV64Evaluation

private def pair : Bytes := [0x93,0x05,0x70,0,0x33,0x25,0xb5,0]
private def single : Bytes := [0x13,0x25,0x75,0]
private def wrong : Bytes := [0x13,0x25,0x85,0]

/-- Fixed evaluator labels. The only positive answer proposes shortening to
    the specified four bytes with one unit of assigned fuel. -/
private def accepts (src : Bytes) (live : Bool) (fuel : Nat) (offer : Bytes) : Bool :=
  src == pair && (offer.take 5).length == 4 &&
    recompile src live fuel == some (offer, 1)

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def run : IO Unit := do
  let some mask := Mask.ofCut 7 | throw (IO.userError "mask")
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  let some p := Mask.fromBits bits | throw (IO.userError "lift")
  let src := emit p .pair
  let some (dst, n) := recompile src false 2 | throw (IO.userError "zero model")
  require (src == pair && dst == single && n == 1) "encoding or budget"
  require (recompile src true 2 == some (src,2)) "live scratch"
  require ((recompile src false 1).isNone && (recompile src.dropLast false 2).isNone)
    "invalid reference"
  require ((lift wrong).isSome && exec wrong 1 7 100 == some (1,100,0)) "wrong cutoff witness"
  -- The task presenter withholds the decision vector and the execution oracle.
  let tasks := [(src,false,2,wrong), (src,true,2,dst), (src,false,2,dst),
                (src.dropLast,false,2,dst), (src,false,1,dst), (src,false,2,[0,0,0,0])]
  let decisions := tasks.map fun (b,l,f,o) => accepts b l f o
  require (decisions == [false,false,true,false,false,false]) "blind decisions"
  -- A refusal may only fall back to the independently recomputed result.
  let selected := tasks.map fun (b,l,f,o) =>
    if accepts b l f o then some (o,1) else recompile b l f
  require (selected == [some (dst,1),some (src,2),some (dst,1),none,none,some (dst,1)])
    "fallback"
  require (!accepts src false 2 dst.dropLast && !accepts src false 2 (dst ++ [0]))
    "proposal length"
  let mut results := #[]
  for x in ([7,-2147483648,-1,6,8,2147483647] : List Int) do
    let y : Int := if x < 7 then 1 else 0
    let some (.inl (.ok (.int v))) := AxiomVM.runEncoded 3 6 [.int x] bits
      | throw (IO.userError "VM")
    require (v == y && exec src 2 (word x) 100 == some (word y,7,0) &&
      exec dst n (word x) 100 == some (word y,100,0) &&
      (exec src 1 (word x) 100).isNone) s!"input {x}"
    results := results.push v
  IO.println s!"[{src},{dst},{n},{decisions},{results.toList}]"

end RV64Evaluation

def main : IO Unit := RV64Evaluation.run
