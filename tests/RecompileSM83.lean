import AxiomProofs.RecompileSM83

open AxiomLang AxiomVM Recompile.SM83
open Recompile.Wasm (Bytes)

namespace RecompileSM83Tests

private def initial (a : UInt8) : State :=
  ⟨⟨a,true,true,true,true⟩,0xfffe,19⟩

example : stepAddImm [0xc6,1] (initial 15) =
    some ⟨⟨16,false,false,true,false⟩,0,27⟩ := rfl
example : stepAddImm [0xc6,1] (initial 255) =
    some ⟨⟨0,true,false,true,true⟩,0,27⟩ := rfl
example : stepAddImm [0xc6,128] (initial 128) =
    some ⟨⟨0,true,false,false,true⟩,0,27⟩ := rfl
example : stepAddImm [0xc6,0] {initial 2 with pc := 65535} =
    some ⟨⟨2,false,false,false,false⟩,1,27⟩ := rfl
example : stepAddImm [0xc6,0] {initial 0 with pc := 100} =
    some ⟨⟨0,true,false,false,false⟩,102,27⟩ := rfl

private def invalid : List Bytes :=
  [[],[0xc6],[0xce,1],[0xcb,0xc6],[0xc6,1,0],[0,0xc6,1]]

#guard invalid.all fun b =>
  (lift b).isNone && (stepAddImm b (initial 0)).isNone && (recompile b).isNone

example : runEncoded 1 3 [.int 255] (bits 1) = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 2 2 [.int 255] (bits 1) = some (.inr ()) := rfl
example : runEncoded 2 3 [.nat 255] (bits 1) = some (.inl (.error .typeMismatch)) := rfl

private def report (imm : UInt8) : IO Unit := do
  let input := [0xc6,imm]
  let some x := lift input | throw (IO.userError "lift")
  let some dst := recompile input | throw (IO.userError "recompile")
  let some code := compile (source x) | throw (IO.userError "compile")
  let bs := encodeCode code
  unless bs == bits imm do throw (IO.userError "VM bytes")
  let mut results := #[]
  for i in [:256] do
    let s := initial (UInt8.ofNat i)
    let some t := stepAddImm input s | throw (IO.userError "step")
    unless decide (t = spec imm s) && t.pc == 0 && t.ticks == 27 do
      throw (IO.userError "state")
    let some (.inl (.ok (.int v))) := runEncoded 2 3 [.int i] bs
      | throw (IO.userError "VM")
    unless v == (i : Int) + imm.toNat do throw (IO.userError "sum")
    results := results.push t.af.pack
  let plans : List Plan := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
  let modules := plans.map fun p => emit p x
  IO.println s!"[{input},{modules},{dst},{results.toList}]"

end RecompileSM83Tests

def main : IO Unit := do
  for n in [:256] do RecompileSM83Tests.report (UInt8.ofNat n)
