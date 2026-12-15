import AxiomProofs.RecompilePacket
import Lean.Data.Json

open Lean Recompile Recompile.Review Recompile.Review.Window Recompile.Review.Packet

namespace RecompilePacketTests

private def x : Event := ⟨⟨⟨.github, 1, 1⟩, .draft, "x", 0⟩, "one", []⟩
private def y : Event := ⟨⟨⟨.geistRank, 1, 1⟩, .note, "", 0⟩, "two", []⟩
private def msg := [y.header, x.header, y.header]
private def price (e : Event) := if e.header.status = .note then 7 else 2

example : packet [x, y] msg = [x, y] := rfl
example : bounded price 9 [x, y] msg = some [y, x, y] := rfl
example : bounded price 8 [x, y] msg = none := rfl
example : publish [x] (review (bounded price 8) [x] [y] msg) = [x] := rfl
example : bounded price 0 [x, y] [] = some [] := rfl
example : bounded price 9 [x] msg = none := rfl
example : lookup [x] [{ x.header with fuel := 1 }] = none := rfl

-- Separate evaluation data. The four canonical programs all return 64.
private def policy : Contract := ⟨2, 65, true, false⟩
private def edit (rev : Nat) (head : String) (fuel : Nat) (context : String)
    (ops : Wasm.Bytes) : Event :=
  ⟨⟨⟨.github, 42, rev⟩, .openPR, head, fuel⟩, context, Wasm.frame ops⟩

private def peak := edit 2 "a" 5 "temporary 66" [65,63,65,3,106,65,126,106]
private def deep := edit 3 "b" 5 "third slot" [65,63,65,3,65,126,106,106]
private def good := edit 4 "c" 5 "exact limit" [65,63,65,2,106,65,127,106]
private def short := edit 5 "c" 4 "budget edit" [65,63,65,2,106,65,127,106]
private def late := edit 6 "d" 6 "late change" [65,63,65,1,106]
private def padded := edit 7 "e" 3 "nonminimal" [65,191,0,65,1,106]
private def draft : Event := ⟨⟨⟨.github, 42, 1⟩, .draft, "a", 5⟩, "pending", peak.artifact⟩
private def note : Event := ⟨⟨⟨.geistRank, 42, 2⟩, .note, "", 0⟩, "境界", []⟩
private def updateNote : Event := ⟨⟨⟨.geistRank, 42, 3⟩, .note, "", 0⟩, "境界 ±1", []⟩
private def merged : Event := ⟨⟨⟨.github, 42, 8⟩, .merged, "d", 6⟩, "merged", late.artifact⟩
private def closed : Event := ⟨⟨⟨.github, 43, 1⟩, .closed, "f", 0⟩, "closed", []⟩

-- A head-only cache would reuse the successful decision after a fuel edit.
example : short.header.head = good.header.head := rfl
example : Wasm.recompile policy good.header.fuel good.artifact =
    some (Wasm.frame [65,192,0], 1) := rfl
example : Wasm.recompile policy short.header.fuel short.artifact = none := rfl
example : Wasm.recompile policy padded.header.fuel padded.artifact = none := rfl

private def trace (repeatReads : Bool) : List (Archive × List Header) :=
  let ask := fun (es : Archive) =>
    (if repeatReads then es ++ es.reverse ++ es else es).map Event.header
  [([draft, note], []), ([peak, note, peak], ask [draft]), ([deep], ask [peak, note]),
   ([], []), ([good], ask [deep, peak]), ([short], ask [good]),
   ([short, good], ask [short, good]), ([late], ask [updateNote]),
   ([late, updateNote], ask [updateNote, good, note]),
   ([padded, { note with context := "changed" }], []),
   ([padded, { closed with header.status := .unclear }], []), ([padded], []),
   ([merged, closed], ask [late]), ([], ask [closed, note, merged, short, good]),
   ([], [{ good.header with fuel := 6 }]), ([], [])]

private def headerJson (h : Header) : Json :=
  let origin := match h.key.origin with | .github => "gh" | .geistRank => "gr"
  let status := match h.status with
    | .draft => "draft" | .openPR => "open" | .merged => "merged"
    | .closed => "closed" | .note => "note" | .unclear => "unclear"
  toJson [toJson origin, toJson h.key.item, toJson h.key.revision,
    toJson status, toJson h.head, toJson h.fuel]

private def eventJson (e : Event) : Json :=
  toJson [headerJson e.header, toJson e.context, toJson (e.artifact.map UInt8.toNat)]

private def weight (e : Event) := (eventJson e).compress.utf8ByteSize + 1

private def decision (e : Event) : Json :=
  if e.header.status = .openPR then
    toJson ((Wasm.recompile policy e.header.fuel e.artifact).map fun (bs, k) =>
      (bs.map UInt8.toNat, k))
  else toJson "context"

private def outcome (r : Report) : Json :=
  toJson (r.changes.map headerJson, r.details.map fun e => (eventJson e, decision e))

private def check (a batch : Archive) (extra : List Header) : Bool :=
  let full := review recover a batch extra
  decide (review lookup a batch extra = full) &&
    match scan a batch with
    | none => full.isNone
    | some b =>
      let req := demand (delta a b) extra
      let reply := packet b req
      let cap := cost weight reply
      let low := review (bounded weight (cap - 1)) a batch extra
      decide (review (bounded weight cap) a batch extra = full ∧
        recover reply.reverse req = recover b req ∧
        (cap = 0 ∨ (low = none ∧ publish a low = a)))

private def checkTrace : Archive → List (Archive × List Header) → Bool
  | _, [] => true
  | a, (batch, extra) :: rest =>
    check a batch extra && checkTrace (publish a (review lookup a batch extra)) rest

#guard checkTrace [] (trace false)
#guard checkTrace [] (trace true)

def run (repeats : Bool) : IO Unit := do
  let mut a : Archive := []
  for (batch, extra) in trace repeats do
    let r := review lookup a batch extra
    let wire := (scan a batch).map fun b =>
      let req := demand (delta a b) extra
      let reply := packet b req
      (List.map headerJson (request req), reply.map eventJson, cost weight reply)
    a := publish a r
    IO.println (toJson [toJson (batch.map eventJson), toJson (extra.map headerJson),
      toJson wire, toJson (r.map outcome), toJson (a.map eventJson)]).compress

end RecompilePacketTests

def main : IO Unit := do
  RecompilePacketTests.run false
  RecompilePacketTests.run true
