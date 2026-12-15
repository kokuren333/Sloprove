import AxiomProofs.RecompileSM83ADC

open AxiomLang AxiomVM Recompile.SM83.ADC
open Recompile.SM83 (State)
open Recompile.Wasm (Bytes)

namespace RecompileSM83ADCTests

private def initial (a : UInt8) (c : Bool) : State :=
  ⟨⟨a,true,true,true,c⟩,0xfffe,19⟩

example : stepAdcImm [0xce,0] (initial 15 false) =
    some ⟨⟨15,false,false,false,false⟩,0,27⟩ := rfl
example : stepAdcImm [0xce,0] (initial 15 true) =
    some ⟨⟨16,false,false,true,false⟩,0,27⟩ := rfl
example : stepAdcImm [0xce,255] (initial 0 true) =
    some ⟨⟨0,true,false,true,true⟩,0,27⟩ := rfl
example : stepAdcImm [0xce,128] (initial 128 false) =
    some ⟨⟨0,true,false,false,true⟩,0,27⟩ := rfl
example : stepAdcImm [0xce,255] {initial 255 true with pc := 65535} =
    some ⟨⟨255,false,false,true,true⟩,1,27⟩ := rfl
example : postFetch 255 (initial 0 true) = ⟨⟨0,true,false,true,true⟩,0xfffe,19⟩ := rfl

-- Folding FF + carry to the byte 00 preserves A but loses H and C.
example : (Recompile.SM83.arithmetic 0 (255 + 1)).pack = 0x80 := rfl
example : (arithmetic 0 255 true).pack = 0xb0 := rfl

private def invalid : List Bytes :=
  [[],[0xce],[0xc6,0],[0xcb,0xce],[0xce,0,0],[0,0xce,1]]

#guard invalid.all fun b =>
  (lift b).isNone && (stepAdcImm b (initial 0 true)).isNone && (recompile b).isNone

example : runEncoded 1 5 [.int 255,.int 1] (bits 1) =
    some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 2 4 [.int 255,.int 1] (bits 1) = some (.inr ()) := rfl
example : runEncoded 2 5 [.int 255,.nat 1] (bits 1) =
    some (.inl (.error .typeMismatch)) := rfl

private def report (imm : UInt8) : IO Unit := do
  let input := [0xce,imm]
  let some x := lift input | throw (IO.userError "lift")
  let some dst := recompile input | throw (IO.userError "recompile")
  let some ops := compile (source x) | throw (IO.userError "compile")
  let bs := encodeCode ops
  unless bs == bits imm do throw (IO.userError "VM bits")
  let mut results := #[]
  for i in [:256] do
    for c in [false,true] do
      let s := initial (UInt8.ofNat i) c
      let some t := stepAdcImm input s | throw (IO.userError "step")
      let hook := postFetch x {s with pc := 0, ticks := 27}
      unless decide (t = spec imm s) && decide (t = hook) && t.pc == 0 && t.ticks == 27 do
        throw (IO.userError "state")
      let some (.inl (.ok (.int v))) := runEncoded 2 5 [.int i,.int c.toNat] bs
        | throw (IO.userError "VM")
      unless v == (i : Int) + imm.toNat + c.toNat do throw (IO.userError "sum")
      results := results.push t.af.pack
  let baseline := emit (unsigned x) x
  IO.println s!"[{input},{baseline},{dst},{results.toList}]"

end RecompileSM83ADCTests

def main : IO Unit := do
  for n in [:256] do RecompileSM83ADCTests.report (UInt8.ofNat n)
