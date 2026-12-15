import AxiomProofs.RecompileReplay
import Lean.Data.Json

open Recompile Recompile.Review

namespace RecompileReplayTests

private def policy : Contract := ⟨3, 63, true, false⟩

private def start : Event :=
  ⟨⟨⟨.github, 7, 1⟩, .draft, "a", 3⟩, "draft", Wasm.frame [65,5,65,3,106]⟩
private def edit : Event :=
  ⟨⟨⟨.github, 7, 2⟩, .openPR, "b", 3⟩, "review", Wasm.frame [65,5,65,4,106]⟩
private def note : Event := ⟨⟨⟨.geistRank, 7, 1⟩, .note, "", 0⟩, "note", []⟩
private def unclear : Event := ⟨⟨⟨.github, 8, 1⟩, .unclear, "", 0⟩, "missing head", []⟩
private def changed := { start with context := "different" }
private def corrupted := { edit with artifact := start.artifact }

example : scan [start] [start, edit, note, edit] = some [start, edit, note] := rfl
example : scan [start] [edit, changed] = none := rfl
example : scan [start] [edit, corrupted] = none := rfl
example : scan [start] [edit, unclear] = none := rfl
example : recover [edit] [start.header] = none := rfl
example : detail { edit.header with head := "c" } [edit] = none := rfl
example : probe policy [start, edit] start.header = some (Wasm.frame [65,8], 1) := rfl
example : probe policy [start, edit] edit.header = some (Wasm.frame [65,9], 1) := rfl
example : probe policy [edit] { edit.header with fuel := 4 } = none := rfl
example : probe { policy with observeSteps := true } [edit] edit.header = none := rfl
example : probe { policy with allowReplacement := false } [edit] edit.header = none := rfl

-- Independent full-history oracle. Check all pairs before choosing first indices.
private def oracle (xs : Archive) : Option Archive :=
  if xs.any fun e => decide (e.header.status = .unclear) ||
      xs.any fun f => decide (e.key = f.key ∧ e ≠ f) then none
  else some ((xs.zipIdx.filter fun (e, i) => decide (e ∉ xs.take i)).map Prod.fst)

private def splitCheck (xs : Archive) (i : Nat) : Bool :=
  let early := xs.take i
  let late := xs.drop i
  let result := oracle xs
  match scan [] early with
  | none => (oracle early).isNone && result.isNone
  | some a =>
    decide (oracle early = some a) &&
    match scan a late with
    | none => result.isNone
    | some b =>
      decide (result = some b ∧ recover b (delta [] a) = some a ∧
        recover b (delta a b) = some (b.drop a.length) ∧
        delta [] a ++ delta a b = b.map Event.header ∧ scan b xs = some b)

private def alphabet := [start, edit, note, unclear, changed, corrupted]
#guard alphabet.all fun a => alphabet.all fun b => alphabet.all fun c =>
  alphabet.all fun d => (List.range 5).all (splitCheck [a,b,c,d])

-- Separate held-out trace. A mid-review edit changes the intermediate peak,
-- while both independently executable modules return 63.
private def left : Event :=
  ⟨⟨⟨.github, 41, 1⟩, .openPR, "f1", 5⟩, "check left peak",
    Wasm.frame [65,63,65,1,106,65,127,106]⟩
private def right : Event :=
  ⟨⟨⟨.github, 41, 2⟩, .openPR, "f2", 5⟩, "edit during review",
    Wasm.frame [65,63,65,1,65,127,106,106]⟩
private def advisory : Event :=
  ⟨⟨⟨.geistRank, 41, 1⟩, .note, "", 0⟩, "例外 — check stack", []⟩
private def revision : Event :=
  ⟨⟨⟨.geistRank, 41, 2⟩, .note, "", 0⟩, "例外 — check stack and fuel", []⟩
private def shortFuel : Event :=
  ⟨⟨⟨.github, 41, 3⟩, .openPR, "f2", 4⟩, "one step short", right.artifact⟩
private def merged : Event := ⟨⟨⟨.github, 41, 4⟩, .merged, "f2", 5⟩, "done", right.artifact⟩
private def closed : Event := ⟨⟨⟨.github, 42, 1⟩, .closed, "f3", 5⟩, "withdrawn", []⟩
private def question : Event := ⟨⟨⟨.github, 43, 1⟩, .unclear, "", 0⟩, "conflicting state", []⟩

private def rounds : List Archive :=
  [[left], [left, advisory, right, right], [], [advisory, left],
   [revision, shortFuel], [merged, closed], [question]]

example : probe policy [left, right] left.header = none := rfl
example : probe policy [left, right] right.header = some (Wasm.frame [65,63], 1) := rfl
example : probe policy [shortFuel] shortFuel.header = none := rfl

open Lean

private def headerJson (h : Header) : Json :=
  let source := match h.key.origin with | .github => "github" | .geistRank => "geistRank"
  let state := match h.status with
    | .draft => "draft" | .openPR => "open" | .merged => "merged"
    | .closed => "closed" | .note => "note" | .unclear => "unclear"
  toJson [toJson source, toJson h.key.item, toJson h.key.revision,
    toJson state, toJson h.head, toJson h.fuel]

private def recordJson (e : Event) : Json :=
  toJson [headerJson e.header, toJson e.context, toJson (e.artifact.map UInt8.toNat)]

private def inspectHeader (a : Archive) (h : Header) : Json :=
  let out := (probe policy a h).map fun (bs, f) => (bs.map UInt8.toNat, f)
  toJson [headerJson h, toJson ((detail h a).map recordJson), toJson out]

end RecompileReplayTests

open RecompileReplayTests Lean

-- Test instrumentation emits all detail for independent validation.
def main : IO Unit := do
  let mut prior : Archive := []
  for batch in rounds do
    let raw := prior ++ batch
    let current := scan prior batch
    unless current = oracle raw do throw (IO.userError "full replay mismatch")
    let report := current.map fun a =>
      ((a.map recordJson), (delta prior a).map (inspectHeader a))
    IO.println (toJson ((batch.map recordJson), report)).compress
    if let some a := current then prior := a
