import AxiomProofs.RecompileNESLDA

open Recompile.NES AxiomVM AxiomProofs.Recompile.NES

namespace RecompileNESLDATests

-- Explicit physical positions, independent of the address translator.
private def banks : List (UInt8 × Nat × Nat) := [(1,16396,16), (2,32780,16400)]

private def image (p : UInt8) (vec pc : Nat) : ByteArray :=
  let hdr := [0x4e,0x45,0x53,0x1a,p,0,0,0,0,0,0,0,0,0,0,0].toByteArray
  let data := hdr ++ ByteArray.mk (Array.replicate (vec + 4 - 16) 0)
  (data.set! vec (UInt8.ofNat pc)).set! (vec+1) (UInt8.ofNat (pc / 256))

private def crossing (p : UInt8) (vec j : Nat) (v : UInt8) : ByteArray :=
  ((image p vec 0xbfff).set! 16399 0xa9).set! j v

private def initial (pc : UInt16) (p : UInt8) : CPU :=
  ⟨0x42,0x11,0x22,0xfd,p,pc,1000⟩

private def check (data : ByteArray) (pc : UInt16) (i j : Nat) (v flags : UInt8)
    (next : UInt16) (count : Nat) : Bool := Id.run do
  let some t := liftResetLDA data | return false
  let some l := inspectBytes data | return false
  return decide (t = ⟨⟨pc.toNat,i⟩,j,v⟩) && (ldaProbes l t).length == count &&
    decide (stepLDA t (initial pc 0xff) = some ⟨v,0x11,0x22,0xfd,flags,next,1002⟩) &&
    (stepLDA t (initial (pc+1) 0xff)).isNone

#guard banks.all fun (p,vec,j) =>
  let data := crossing p vec j 0x80
  let chr := (data.set! 5 1) ++ ByteArray.mk (Array.replicate 8192 0xee)
  check data 0xbfff 16399 j 0x80 0xfd 0xc001 20 &&
    check chr 0xbfff 16399 j 0x80 0xfd 0xc001 20 &&
    check (crossing p vec j 0) 0xbfff 16399 j 0 0x7f 0xc001 20 &&
    check ((image p vec 0xfffb).set! (vec-1) 0xa9) 0xfffb (vec-1) vec 0xfb 0xfd 0xfffd 19 &&
    check (((image p vec 0xfffe).set! (vec+2) 0xa9).set! (vec+3) 1)
      0xfffe (vec+2) (vec+3) 1 0x7d 0 20 &&
    [ByteArray.empty, data.extract 0 (data.size-1), data.push 0, data.set! 0 0,
     data.set! 6 4, data.set! 6 16, data.set! 7 8, data.set! 15 1, data.set! 16399 0xea,
     data.set! (vec+1) 0x7f, (image p vec 0xffff).set! (vec+3) 0xa9].all
       (fun d => (liftResetLDA d).isNone)

def replay : IO Unit := do
  for (p,vec,j) in banks do
    for v in [:256] do
      let data := crossing p vec j (UInt8.ofNat v)
      let some t := liftResetLDA data | throw (IO.userError "lift refused")
      let some (.inl (.ok (.int a))) := runEncoded 1 1 [] t.bits
        | throw (IO.userError "VM refused")
      let rows := (List.range 256).map fun status =>
        match stepLDA t (initial 0xbfff (UInt8.ofNat status)) with
        | none => []
        | some r => [r.a.toNat,r.x.toNat,r.y.toNat,r.sp.toNat,r.p.toNat,r.pc.toNat,r.cycles]
      let header := (data.extract 0 16).toList
      let vector := (data.extract vec (vec+2)).toList
      let payload := [data[16399]!,data[j]!]
      let result := [t.entry.pc,t.entry.offset,t.operandOffset,t.imm.toNat]
      IO.println s!"[{data.size},{header},{vec},{vector},{j},{payload},{result},{t.bits},{a},{rows}]"

end RecompileNESLDATests

def main := RecompileNESLDATests.replay
