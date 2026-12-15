import AxiomProofs.RecompileWindow
import Lean.Data.Json

open Recompile Recompile.Review Recompile.Review.Window

namespace RecompileWindowTests

private def policy : Contract := ⟨3, 64, true, false⟩

-- Development controls. Empty demand, exact capacity, duplicate demand,
-- late arrival and an actually absent revision.
private def first : Event := ⟨⟨⟨.github, 1, 1⟩, .draft, "d", 0⟩, "draft", []⟩
private def later : Event := ⟨⟨⟨.github, 1, 2⟩, .closed, "d", 0⟩, "end", []⟩

example : review (fetch 0) [first] [] [] = some ⟨[first], [], []⟩ := rfl
example : recover (recent 1 [first, later]) [first.header] = none := rfl
example : need [first.header] [first, later] = 2 := rfl
example : recover (recent 2 [first, later]) [first.header] = some [first] := rfl
example : review (fetch 1) [first] [later] [first.header, first.header] =
    some ⟨[first, later], [later.header], [first, first]⟩ := rfl
example : review (fetch 1) [] [later] [first.header] = none := rfl
example : publish [] (review (fetch 1) [] [later] [first.header]) = [] := rfl

-- Evaluation trace disjoint from the controls. Keep the same capacity
-- throughout. The reviewer can request an older revision explicitly.
private def left : Event :=
  ⟨⟨⟨.github, 9, 1⟩, .openPR, "aa", 5⟩, "inspect minimum",
    Wasm.frame [65,64,65,127,106,65,1,106]⟩
private def right : Event :=
  ⟨⟨⟨.github, 9, 2⟩, .openPR, "bb", 5⟩, "edit during review",
    Wasm.frame [65,64,65,127,65,1,106,106]⟩
private def short : Event :=
  ⟨⟨⟨.github, 9, 3⟩, .openPR, "bb", 4⟩, "same head, new budget", right.artifact⟩
private def bad : Event :=
  ⟨⟨⟨.github, 10, 1⟩, .openPR, "cc", 3⟩, "truncated", [0,97,115,109]⟩
private def edge : Event :=
  ⟨⟨⟨.github, 11, 1⟩, .openPR, "dd", 4⟩, "positive boundary",
    Wasm.frame [65,63,65,1,106]⟩
private def memo : Event := ⟨⟨⟨.geistRank, 9, 1⟩, .note, "", 0⟩, "例外", []⟩
private def edit : Event := ⟨⟨⟨.geistRank, 9, 2⟩, .note, "", 0⟩, "例外 + fuel", []⟩
private def unclear : Event := ⟨⟨⟨.github, 10, 2⟩, .unclear, "", 0⟩, "status?", []⟩
private def merged : Event := ⟨⟨⟨.github, 9, 4⟩, .merged, "bb", 5⟩, "done", right.artifact⟩
private def closed : Event := ⟨⟨⟨.github, 10, 3⟩, .closed, "cc", 0⟩, "closed", []⟩
private def draft : Event := ⟨⟨⟨.github, 12, 1⟩, .draft, "ee", 3⟩, "hold", edge.artifact⟩

private def tasks : List (Archive × List Header) :=
  [([left], []), ([memo, right, left, right], []), ([], []),
   ([memo, left], [memo.header]), ([short], [left.header]),
   ([bad], [edit.header]), ([bad, edit], [memo.header, edit.header]),
   ([edge, { right with context := "collision" }], []),
   ([edge, unclear], []), ([edge], []), ([draft, merged, closed], []),
   ([], [right.header, left.header, right.header]), ([], [])]

private def slots := 2

-- Enumerate capacities to one beyond saturation against full recovery.
private def capacityCheck (a : Archive) (msg : List Header) : Bool :=
  (List.range (a.length + 2)).all fun n =>
    let full := recover a msg
    decide (recover (recent n a) msg = (if need msg a ≤ n then full else none) ∧
      fetch n a msg = full)

private def checkTrace : Archive → List (Archive × List Header) → Bool
  | _, [] => true
  | a, (batch, extra) :: rest =>
    let r := review (fetch slots) a batch extra
    decide (r = review recover a batch extra) &&
    (match scan a batch with
      | none => r.isNone
      | some b => capacityCheck b (demand (delta a b) extra)) &&
    checkTrace (publish a r) rest

#guard checkTrace [] tasks
example : Wasm.recompile policy 5 left.artifact = none := rfl
example : Wasm.recompile policy 5 right.artifact = some (Wasm.frame [65,64], 1) := rfl
example : Wasm.recompile policy 4 right.artifact = none := rfl
example : Wasm.recompile policy 4 edge.artifact = some (Wasm.frame [65,192,0], 2) := rfl

open Lean

private def headerJson (h : Header) : Json :=
  let src := match h.key.origin with | .github => "gh" | .geistRank => "gr"
  let state := match h.status with
    | .draft => "draft" | .openPR => "open" | .merged => "merged"
    | .closed => "closed" | .note => "note" | .unclear => "unclear"
  toJson [toJson src, toJson h.key.item, toJson h.key.revision,
    toJson state, toJson h.head, toJson h.fuel]

private def eventJson (e : Event) : Json :=
  toJson [headerJson e.header, toJson e.context, toJson (e.artifact.map UInt8.toNat)]

private def decision (e : Event) : Json :=
  if e.header.status = .openPR then
    toJson ((Wasm.recompile policy e.header.fuel e.artifact).map fun (bs, k) =>
      (bs.map UInt8.toNat, k))
  else toJson "context"

private def outcome (r : Report) : Json :=
  toJson (r.changes.map headerJson, r.details.map fun e => (eventJson e, decision e))

end RecompileWindowTests

open RecompileWindowTests Lean

-- Diagnostic fields are separate from the measured messages.
def main : IO Unit := do
  let mut a : Archive := []
  for (batch, extra) in tasks do
    let r := review (fetch slots) a batch extra
    let window := (scan a batch).map fun b =>
      let msg := demand (delta a b) extra
      (need msg b, (recover (recent slots b) msg).isSome)
    a := publish a r
    IO.println (toJson [toJson (batch.map eventJson), toJson (extra.map headerJson),
      toJson window, toJson (r.map outcome), toJson (a.map eventJson)]).compress
