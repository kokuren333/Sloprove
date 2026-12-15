import AxiomProofs.RecompileNESLDAEOR

open Recompile.NES AxiomVM

namespace RecompileNESLDAEORTests

-- PRG count, reset vector and physical start of the upper CPU window.
private def banks : List (UInt8 × Nat × Nat) := [(1,16396,16), (2,32780,16400)]

private def image (p : UInt8) (vec pc : Nat) : ByteArray :=
  let hdr := [0x4e,0x45,0x53,0x1a,p,0,0,0,0,0,0,0,0,0,0,0].toByteArray
  let data := hdr ++ ByteArray.mk (Array.replicate (vec + 4 - 16) 0)
  (data.set! vec (UInt8.ofNat pc)).set! (vec+1) (UInt8.ofNat (pc / 256))

private def initial (pc : UInt16) (p : UInt8) : CPU :=
  ⟨0x42,0x11,0x22,0xfd,p,pc,1000⟩

private def crossing (p : UInt8) (vec j : Nat) : ByteArray :=
  ((image p vec 0xbffe).set! 16398 0xa9).set! j 0x49

private def check (data : ByteArray) (pc : UInt16) (v flags : UInt8) : Bool := Id.run do
  let some t := liftResetLDAEOR data | return false
  let some (.inl (.ok (.int actual))) := runEncoded 1 1 [] t.bits | return false
  let some (.inr ()) := runEncoded 1 0 [] t.bits | return false
  let some (.inl (.error .stackOverflow)) := runEncoded 0 1 [] t.bits | return false
  return decide (stepLDAEOR t (initial pc 0xff) =
      some ⟨v,0x11,0x22,0xfd,flags,pc+4,1004⟩) &&
    (stepLDAEOR t (initial (pc+1) 0xff)).isNone &&
    actual == Int.ofNat v.toNat

#guard banks.all fun (p,vec,j) =>
  let base := (crossing p vec j).set! (j+1) 0x80
  let zero := base.set! 16399 0x80
  let chr := (zero.set! 5 1) ++ ByteArray.mk (Array.replicate 8192 0xee)
  let wrong := zero.set! j 0xea
  let wrap := ((image p vec 0xfffe).set! (vec+2) 0xa9).set! (vec+3) 1
  let late := ((image p vec 0xfff9).set! (vec-3) 0xa9).set! (vec-1) 0x49
  check zero 0xbffe 0 0x7f && check base 0xbffe 0x80 0xfd &&
    check chr 0xbffe 0 0x7f && check late 0xfff9 0xf9 0xfd &&
    (liftResetLDA wrong).isSome && (liftResetLDA wrap).isSome &&
    [wrong,wrap,zero.set! 16398 0xea,zero.set! 6 4,zero.set! 7 8,
     zero.extract 0 (zero.size-1), zero.push 0, ByteArray.empty].all
       (fun d => (liftResetLDAEOR d).isNone)

-- An apparent contiguous instruction at $BFFD overwrites the reset page on one bank.
#guard Id.run do
  let d := (((image 1 16396 0xbffd).set! 16398 0x80).set! 16399 0x49).set! 16 0x80
  let overwritten := d.set! 16397 0xa9
  return decide (resetEntry d = some ⟨0xbffd,16397⟩) && (liftResetLDAEOR d).isNone &&
    decide (resetEntry overwritten = some ⟨0xa9fd,10765⟩) && (liftResetLDAEOR overwritten).isNone

#guard Id.run do
  let d := (((image 2 32780 0xbffd).set! 16397 0xa9).set! 16399 0x49).set! 16400 0x80
  return check d 0xbffd 0x80 0xfd && check (d.set! 16398 0x80) 0xbffd 0 0x7f &&
    (liftResetLDAEOR (d.set! 16399 0xea)).isNone

private def row (s : CPU) : List Nat :=
  [s.a.toNat,s.x.toNat,s.y.toNat,s.sp.toNat,s.p.toNat,s.pc.toNat,s.cycles]

def replay : IO Unit := do
  for (p,vec,j) in banks do
    let base := crossing p vec j
    let header := (base.extract 0 16).toList
    let vector := (base.extract vec (vec+2)).toList
    IO.println s!"[{base.size},{header},{vec},{vector},{j}]"
    for a in [:256] do
      let left := base.set! 16399 (UInt8.ofNat a)
      for b in [:256] do
        let d := left.set! (j+1) (UInt8.ofNat b)
        let some t := liftResetLDAEOR d | throw (IO.userError "block refused")
        let fetch := [d[16398]!,d[16399]!,d[j]!,d[j+1]!]
        let loc := [t.lda.entry.pc,t.lda.entry.offset,t.lda.operandOffset,t.opcodeOffset,
          t.operandOffset,t.lda.imm.toNat,t.mask.toNat]
        let states := [0xfe,0xff].map fun status =>
          let s := initial 0xbffe status
          [stepLDA t.lda s,stepLDAEOR t s].map fun r => (r.map row).getD []
        -- One stream per distinct result on each layout when the first operand is 0x80.
        if a == 0x80 then
          let some (.inl (.ok (.int v))) := runEncoded 1 1 [] t.bits
            | throw (IO.userError "VM refused")
          IO.println s!"[{fetch},{loc},{states},{t.bits},{v}]"
        else
          IO.println s!"[{fetch},{loc},{states}]"

end RecompileNESLDAEORTests

def main := RecompileNESLDAEORTests.replay
