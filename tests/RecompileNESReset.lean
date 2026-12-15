import AxiomProofs.RecompileNESReset

open Recompile.NES

namespace RecompileNESResetTests

-- PRG count, CHR count, physical position of the vector, image size.
private def layouts : List (UInt8 × UInt8 × Nat × Nat) :=
  [(1,0,16396,16400), (1,1,16396,24592), (2,0,32780,32784), (2,1,32780,40976)]

private def image (p c : UInt8) (v n pc : Nat) : ByteArray :=
  let header := [0x4e,0x45,0x53,0x1a,p,c,0,0,0,0,0,0,0,0,0,0].toByteArray
  let data := header ++ ByteArray.mk (Array.replicate (n - 16) 0)
  let data := (data.set! v (UInt8.ofNat pc)).set! (v+1) (UInt8.ofNat (pc / 256))
  if c == 0 then data else (data.set! (n-4) 0xff).set! (n-3) 0x7f

#guard layouts.all fun (p,c,v,n) =>
  let run := fun pc => resetEntry (image p c v n pc)
  let base := image p c v n 0xc134
  decide (run 0xc134 = some ⟨0xc134, if p = 1 then 324 else 16708⟩) &&
    decide (run 0x8134 = some ⟨0x8134,324⟩) &&
    decide (run 0x8000 = some ⟨0x8000,16⟩) &&
    decide (run 0xffff = some ⟨0xffff,v+3⟩) &&
    (run 0x7fff).isNone && (run 0).isNone &&
    (resetEntry (base.extract 0 (n-1))).isNone &&
    (resetEntry (base.push 0)).isNone && (resetEntry (base.set! 6 4)).isNone &&
    (resetEntry (base.set! 6 16)).isNone &&
    (inspectBytes base).any (fun l => (prgOffset l 65536).isNone)

#guard (prgOffset ⟨⟨16,0⟩,⟨16,0⟩⟩ 0x8000).isNone
#guard (prgOffset ⟨⟨0,32768⟩,⟨32768,0⟩⟩ 0xffff).isNone
#guard (resetEntry ByteArray.empty).isNone

private def report (data : ByteArray) (v : Nat) : IO Unit := do
  let result := match resetEntry data with
    | some e => [e.pc,e.offset]
    | none => []
  let header := (data.extract 0 16).toList
  let vec := (data.extract v (v+2)).toList
  -- The only other nonzero payload, when present, is the two-byte CHR decoy.
  let decoy := if v + 8194 ≤ data.size then (data.extract (v+8192) (v+8194)).toList else []
  IO.println s!"[{data.size},{header},{v},{vec},{decoy},{result}]"

def replay : IO Unit := do
  for (p,c,v,n) in layouts do
    let base := image p c v n 0xc134
    if c == 0 then
      let some l := inspectBytes base | throw (IO.userError "layout refused")
      for page in [:256] do
        let offsets := (List.range 256).map fun i =>
          match prgOffset l (page*256+i) with
          | some offset => Int.ofNat offset
          | none => -1
        IO.println s!"[{p},{page},{offsets}]"
    for pc in [0,0x7fff,0x8000,0x8134,0xbfff,0xc000,0xc134,0xfffc,0xffff] do
      report (image p c v n pc) v
    report (base.extract 0 (n-1)) v
    report (base.push 0) v
    report (base.set! 6 4) v
    report (base.set! 6 16) v

end RecompileNESResetTests

def main := RecompileNESResetTests.replay
