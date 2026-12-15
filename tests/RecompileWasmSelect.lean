import AxiomProofs.RecompileWasmSelect

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide

namespace RecompileWasmSelectTests

private def policy : Contract := ⟨3, 8192, true, false⟩
private def zeroRef : Request := (frame [65,1,65,127,106,65,0,106], 8)
private def zero : Request := (frame [65,0], 4)
private def pair : Request := (frame [65,0,65,0,106], 6)
private def padded : Request := (frame [65,128,0], 4)
private def wideRef : Request := (frame [65,255,63,65,1,106], 3)
private def wide : Request := (frame [65,128,192,0], 1)
private def wrong : Request := (frame [65,129,192,0], 1)
private def truncated : Request := (zero.1.dropLast, 4)
private def trailing : Request := (zero.1 ++ [0], 4)

private def kept (c : Contract) (r p : Request) : Bool :=
  !accepts c r p && Wide.select c r p == r

#guard accepts policy zeroRef zero && accepts policy wideRef wide
#guard kept policy zero zero && kept policy zeroRef (zero.1, 5)
#guard kept {policy with allowReplacement := false} zeroRef zero
#guard kept {policy with observeSteps := true} zeroRef zero
#guard kept {policy with maxStack := 1} wideRef wide
#guard kept policy (wideRef.1, 2) wide
#guard kept policy (wideRef.1, 0) (wide.1, 0)
#guard kept {policy with maxAbs := 8193} wideRef wrong
#guard monitor policy pair == some (0, 3) && pair.1.length == 37 &&
  pair.1.length < zeroRef.1.length && kept policy zeroRef pair
#guard [padded, truncated, trailing, (zero.1.set 29 5, 4),
    (List.replicate 156 0, 4)].all fun bad =>
  (monitor policy bad).isNone && kept policy zeroRef bad && kept policy bad zero

-- At s = 1 both orders return -75. Step three reaches -25 or -150.
private def orderedSum (s : Int) (highPeak : Bool) : IntSum :=
  let a := IntSum.lit (s * -100)
  let b := IntSum.lit (s * 75)
  let d := IntSum.lit (s * -50)
  if highPeak then .add (.add a d) b else .add (.add a b) d

private def check (s : Int) (highPeak : Bool) : IO Unit := do
  let t := orderedSum s highPeak
  let v := s * -75
  let some src := emit t | throw (IO.userError "source")
  let some dst := Wide.encode v | throw (IO.userError "proposal")
  let some code := compile t.source | throw (IO.userError "compile")
  unless code == t.lower && Wide.run src == some v && Wide.run dst == some v do
    throw (IO.userError "lifted value")
  match runEncoded 3 8 [] (encodeCode code) with
  | some (.inl (.ok (.int x))) => unless x == v do throw (IO.userError "VM result")
  | _ => throw (IO.userError "VM failure")
  IO.println s!"[{src},{dst}]"
  for cap in [99,100,127,149,150] do
    for slots in [1,2,3] do
      for fuel in [4,5,8] do
        for offered in [0,1,3,4,5] do
          let c : Contract := ⟨slots,cap,true,false⟩
          let ref := (src,fuel)
          let proposal := (dst,offered)
          let ok := accepts c ref proposal
          let chosen := Wide.select c ref proposal
          let expected := slots ≥ 2 && cap ≥ (if highPeak then 150 else 100) &&
            fuel ≥ 5 && offered + 4 == fuel
          unless ok == expected && chosen == (if expected then proposal else ref) &&
              monitor c chosen == monitor c ref &&
              ok == (Wide.recompile c fuel src == some proposal) do
            throw (IO.userError "selection or fallback")
          IO.println s!"[{ok},{(monitor c ref).isSome},{(monitor c proposal).isSome},{chosen.2}]"

end RecompileWasmSelectTests

open RecompileWasmSelectTests

def main : IO Unit := do
  for s in [(-1 : Int),1] do
    for highPeak in [false,true] do
      check s highPeak
  for p in [zeroRef,zero,pair,padded,wideRef,wide,wrong,truncated,trailing] do
    IO.println s!"{p.1}"
