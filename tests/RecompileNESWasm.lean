import AxiomProofs.RecompileNESWasm

open Recompile Recompile.NES Recompile.NES.LDAWasm

namespace RecompileNESWasmTests

-- Explicit physical locations for the two $BFFF crossings.
private def banks : List (UInt8 × Nat × Nat) := [(1,16396,16), (2,32780,16400)]

private def crossing (p : UInt8) (vec j : Nat) (v : UInt8) : ByteArray :=
  let hdr := [0x4e,0x45,0x53,0x1a,p,0,0,0,0,0,0,0,0,0,0,0].toByteArray
  let data := hdr ++ ByteArray.mk (Array.replicate (vec + 4 - 16) 0)
  let data := (data.set! vec 0xff).set! (vec+1) 0xbf
  (data.set! 16399 0xa9).set! j v

#guard banks.all fun (p,vec,j) =>
  let d := crossing p vec j 0x80
  let wrap := (d.set! (vec+1) 0xff).set! (vec+3) 0xa9
  (compileResetLDA d 0xc000).isNone && (compileResetLDA wrap 0xffff).isNone &&
    [d.set! 0 0, d.set! 6 4, d.set! 6 16, d.set! 16399 0xea,
      d.extract 0 (d.size-1), d.push 0].all fun bad => (compileResetLDA bad 0xbfff).isNone

#guard [(0,255,0x007f),(127,130,0x7f00),(128,2,0x8080),(255,255,0xfffd)].all
    fun (v,p,w) => Id.run do
      let some b := compileResetLDA (crossing 1 16396 16 v) 0xbfff | return false
      return run b p 2 == some w && (run b p 1).isNone && (run b p 0).isNone &&
        (decode b.dropLast).isNone && (decode (b ++ [0])).isNone &&
        (decode (b.set 28 0)).isNone && (decode (b.set (b.length-2) 113)).isNone

#guard digits 8191 == [255,63] && digits 8192 == [128,192,0] &&
  decode (frame [130,128,0]) == some 2 && (decode (frame [128,64])).isNone &&
  (decode (frame [128,128,128])).isNone && (decode (frame [0,0])).isNone

#guard Id.run do
  let some t := liftResetLDA (crossing 1 16396 16 0) | return false
  return check t (frame [130,128,0]) && !check t (frame [3])

-- Experimental comparison only. Shift the accumulator at runtime and OR
-- in the constant flags only when needed.
private def shifted (v : UInt8) : Wasm.Bytes :=
  let flags := if v = 0 then 2 else if v.toNat < 128 then 0 else 128
  let ops := [32,0,65,253,0,113] ++ Wasm.constant v.toNat ++ [65,8,116,114] ++
    (if flags = 0 then [] else Wasm.constant flags ++ [114])
  Mask.header ++ [UInt8.ofNat (ops.length+4),1,UInt8.ofNat (ops.length+2),0] ++ ops ++ [11]

def replay : IO Unit := do
  for (p,vec,j) in banks do
    for v in [:256] do
      let data := crossing p vec j (UInt8.ofNat v)
      let some t := liftResetLDA data | throw (IO.userError "lift refused")
      let some b := compileResetLDA data 0xbfff | throw (IO.userError "compile refused")
      let mutant := b.set 39 (b[39]! ^^^ 1)
      unless check t b && (decode mutant).isSome && !check t mutant do
        throw (IO.userError "literal validation mismatch")
      let mut words := #[]
      for status in [:256] do
        let s : CPU := ⟨0x42,0x11,0x22,0xfd,UInt8.ofNat status,0xbfff,1000⟩
        let some r := stepLDA t s | throw (IO.userError "step refused")
        unless r.pc == 0xc001 && r.cycles == 1002 && run b s.p 2 == some r.packed do
          throw (IO.userError "step mismatch")
        words := words.push r.packed
      let h := (data.extract 0 16).toList
      let pair := (data.extract vec (vec+2)).toList
      let fetch := [data[16399]!,data[j]!]
      IO.println s!"[{data.size},{h},{vec},{pair},{j},{fetch},{b},{shifted t.imm},{words.toList}]"

end RecompileNESWasmTests

def main := RecompileNESWasmTests.replay
