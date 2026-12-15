import AxiomProofs.RecompileNESFusion

open Recompile Recompile.NES Recompile.NES.LDAWasm

namespace RecompileNESFusionTests

-- The reset vector and the EOR opcode at $C000 have separate physical offsets.
private def layouts : List (UInt8 × Nat × Nat) := [(1,16396,16), (2,32780,16400)]

private def image (banks : UInt8) (vec j : Nat) : ByteArray :=
  let h := [78,69,83,26,banks,0,0,0,0,0,0,0,0,0,0,0].toByteArray
  let d := h ++ ByteArray.mk (Array.replicate (vec - 12) 0)
  (((d.set! vec 0xfe).set! (vec+1) 0xbf).set! 16398 0xa9).set! j 0x49

private def initial (p : UInt8) : CPU := ⟨0x42,0x11,0x22,0xfd,p,0xbffe,1000⟩

#guard [(0,42),(1,43),(31,43),(32,44),(255,44)].all fun (v,n) => Id.run do
  let d := ((image 1 16396 16).set! 16399 255).set! 17 (255 ^^^ v)
  let some b := compileResetLDAEOR d 0xbffe false | return false
  let mutant := b.set 39 (b[39]! ^^^ 1)
  return b.length == n && checkResetLDAEOR d 0xbffe false b &&
    (decode mutant).isSome && !checkResetLDAEOR d 0xbffe false mutant

#guard layouts.all fun (banks,vec,j) => Id.run do
  let zero := image banks vec j
  let neg := (zero.set! 16399 128).set! (j+1) 128
  let some a := liftResetLDAEOR zero | return false
  let some b := liftResetLDAEOR neg | return false
  let some out := compileResetLDAEOR zero 0xbffe false | return false
  let s := initial 255
  let mid := fun t => (stepLDA t s).map CPU.packed
  let final : CPU := ⟨0,17,34,253,127,0xc002,1004⟩
  return mid a.lda == some 0x007f && mid b.lda == some 0x80fd &&
    [a,b].all (fun t => decide (stepLDAEOR t s = some final)) &&
    run out 255 2 == some 0x007f && (run out 255 1).isNone && (run out 255 0).isNone &&
    [zero,neg].all fun d =>
      compileResetLDAEOR d s.pc false == some out && (compileResetLDAEOR d s.pc true).isNone &&
      !checkResetLDAEOR d s.pc true out && checkResetLDAEOR d s.pc false (frame [130,128,0]) &&
      !checkResetLDAEOR d s.pc false (frame [3]) && !checkResetLDAEOR d s.pc false out.dropLast &&
      !checkResetLDAEOR d s.pc false (out ++ [0]) &&
      !checkResetLDAEOR (d.set! (j+1) 1) s.pc false out &&
      !checkResetLDAEOR d 0xbfff false out && (compileResetLDAEOR d 0xbfff false).isNone

#guard layouts.all fun (banks,vec,j) =>
  let d := image banks vec j
  let wrap := ((d.set! (vec+1) 255).set! (vec+2) 0xa9).set! (vec+3) 1
  (liftResetLDA wrap).isSome && (compileResetLDAEOR wrap 0xfffe false).isNone &&
    [d.set! j 0xea, d.set! 16398 0xea, d.set! 0 0, d.set! 6 4, d.set! 7 8,
      d.extract 0 (d.size-1), d.push 0, ByteArray.empty].all fun bad =>
        (compileResetLDAEOR bad 0xbffe false).isNone &&
        !checkResetLDAEOR bad 0xbffe false (frame [2])

-- With one bank, $BFFB can load #$FB but the next opcode is forced to BF.
#guard layouts.all fun (banks,vec,j) =>
  let d := image banks vec j
  let early := (d.set! vec 0xfb).set! 16395 0xa9
  let early := if banks = 2 then (early.set! 16396 0xfb).set! 16397 0x49 else early
  let late := (d.set! vec 0xfd).set! 16399 0x49
  let late := if banks = 2 then late.set! 16397 0xa9 else late
  (liftResetLDA early).isSome &&
    (compileResetLDAEOR early 0xbffb false).isSome == (banks == 2) &&
    (compileResetLDAEOR late 0xbffd false).isSome == (banks == 2)

-- Experimental second call on a packed A/P. Save A XOR y in local 1,
-- then combine preserved flags, the shifted byte, bit 7 and the zero test.
private def eorModule (y : Nat) : Wasm.Bytes :=
  let body := [1,1,127,32,0,65,253,0,113,32,0,65,8,118] ++ Wasm.constant y ++
    [115,34,1,65,8,116,114,32,1,65,128,1,113,114,32,1,69,65,1,116,114,11]
  Mask.header ++ [UInt8.ofNat (body.length+2),1,UInt8.ofNat body.length] ++ body

def replay : IO Unit := do
  for y in [:256] do
    IO.println s!"{eorModule y}"
  for (banks,vec,j) in layouts do
    let base := image banks vec j
    let header := (base.extract 0 16).toList
    let vector := (base.extract vec (vec+2)).toList
    IO.println s!"[{base.size},{header},{vec},{vector},{j}]"
    for x in [:256] do
      let left := base.set! 16399 (UInt8.ofNat x)
      let some first := compileResetLDA left 0xbffe | throw (IO.userError "LDA refused")
      IO.println s!"{first}"
      for y in [:256] do
        let d := left.set! (j+1) (UInt8.ofNat y)
        let some t := liftResetLDAEOR d | throw (IO.userError "lift refused")
        let some b := compileResetLDAEOR d 0xbffe false | throw (IO.userError "compile refused")
        let s := initial (UInt8.ofNat (x+y))
        let some r := stepLDAEOR t s | throw (IO.userError "step refused")
        unless run b s.p 2 == some r.packed && checkResetLDAEOR d s.pc false b &&
            (compileResetLDAEOR d s.pc true).isNone && r.pc == 0xc002 && r.cycles == 1004 do
          throw (IO.userError "projection mismatch")
        let fetch := [d[16398]!,d[16399]!,d[j]!,d[j+1]!]
        IO.println s!"[{fetch},{b},{r.packed}]"

end RecompileNESFusionTests

def main := RecompileNESFusionTests.replay
