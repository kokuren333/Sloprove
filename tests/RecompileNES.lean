import AxiomProofs.RecompileNES

open Recompile.NES

namespace RecompileNESTests

private def image (p c : UInt8) (n : Nat) : ByteArray :=
  let header := [0x4e,0x45,0x53,0x1a,p,c,0,0,0,0,0,0,0,0,0,0].toByteArray
  header ++ ByteArray.mk (Array.replicate (n - 16) 0)

-- Independent endpoints, including empty CHR at EOF.
private def sizes : List (UInt8 × UInt8 × Nat × Nat) :=
  [(1,0,16400,16400), (1,1,16400,24592), (2,0,32784,32784), (2,1,32784,40976)]

#guard sizes.all fun (p,c,splitAt,eof) =>
  let expected : Layout := ⟨⟨16,splitAt - 16⟩, ⟨splitAt,eof - splitAt⟩⟩
  decide (inspectBytes (image p c eof) = some expected) &&
    (inspectBytes (image p c (eof - 1))).isNone &&
    (inspectBytes (image p c (eof + 1))).isNone

-- Counts can be wrong even when the length matches another valid declaration.
#guard (inspectBytes (image 0 2 16400)).isNone
#guard (inspectBytes (image 1 2 32784)).isNone
#guard (inspectBytes ((image 1 0 16912).set! 6 4)).isNone
#guard (inspectBytes ((image 1 0 16400).set! 7 8)).isNone
#guard (inspectBytes ((image 1 0 16400).extract 0 15)).isNone
#guard (inspectBytes ((image 1 0 16400).set! 6 3)).isSome
#guard (inspectBytes ((image 1 0 16400).set! 15 1)).isNone

-- Mark both sides of the boundary so a one-byte shift is observable.
#guard
  let data := ((image 2 1 40976).set! 32783 0xa5).set! 32784 0x5a
  match inspectBytes data with
  | none => false
  | some l =>
    let prg := data.extract l.prg.offset l.prg.stop
    let chr := data.extract l.chr.offset l.chr.stop
    prg[32767]? == some 0xa5 && chr[0]? == some 0x5a &&
      (data.extract 0 16 ++ prg ++ chr) == data

-- Send only a fixture recipe and the observed ranges. Payloads are zero
-- except for the indicated last byte on inputs longer than the header.
private def report (data : ByteArray) : IO Unit := do
  let header := (data.extract 0 16).toList
  let last := if data.size > 16 then data[data.size - 1]! else 0
  let ranges := match inspectBytes data with
    | none => []
    | some l => [l.prg.offset, l.prg.length, l.chr.offset, l.chr.length]
  IO.println s!"[{data.size},{header},{last},{ranges}]"

def replay : IO Unit := do
  for (p,c,_,n) in sizes do
    let full := image p c n
    for flag in [:4] do report (full.set! 6 (UInt8.ofNat flag))
    report (full.extract 0 (n - 1))
    report (full.push 0)
    report (full.set! (n - 1) 255)
  for (p,c,n) in [(0,0,16),(0,2,16400),(1,2,32784),(3,0,49168)] do
    report (image p c n)
  report ((image 1 0 16912).set! 6 4)
  let base := image 1 0 16400
  for i in [:16] do
    report (base.extract 0 i)
    for x in [:256] do
      if x != base[i]!.toNat then report (base.set! i (UInt8.ofNat x))

end RecompileNESTests

def main := RecompileNESTests.replay
