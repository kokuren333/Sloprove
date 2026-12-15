import AxiomProofs.RecompileClamp

open AxiomVM Recompile Recompile.Clamp
open Recompile.Wasm (Bytes)

namespace RecompileClampTests

private def sample : Clamp := ⟨-1,1,by decide⟩
private def other : Clamp := ⟨0,1,by decide⟩
private def nested := sample.emit .nested
private def eager := sample.emit .eager
private def compact := sample.emit .reordered

example : make (-65) 1 = none := rfl
example : make 0 64 = none := rfl
example : make 1 1 = none := rfl
example : make 1 (-1) = none := rfl
example : Clamp.run compact 2147483648 = none := rfl
example : Clamp.run compact (-2147483649) = none := rfl
example : runEncoded 4 11 [.int (-2)] sample.bits = some (.inl (.error .stackOverflow)) := rfl
example : runEncoded 5 10 [.int 1] sample.bits = some (.inr ()) := rfl
example : runEncoded 5 11 [.nat 1] sample.bits = some (.inl (.error .typeMismatch)) := rfl
example : runEncoded 5 11 [] sample.bits = some (.inl (.error .unboundVar)) := rfl
example : recompile 4 eager = none := rfl
example : recompile 5 eager = some compact := rfl
example : recompile 1 nested = none := rfl
example : recompile 3 nested = some nested := rfl
example : recompile 4 nested = some compact := rfl
example : (sample.tree .eager).execute (-2) 4 = none := rfl
example : (sample.tree .reordered).execute (-2) 4 = some (-1) := rfl

private def badBits : List (List Bool) :=
  [sample.bits.dropLast, List.replicate 310 false, sample.bits ++ encodeCode [.select],
   encodeCode (sample.code.set 3 (.pushInt 0)), encodeCode (sample.code.set 4 (.load 1)),
   encodeCode (sample.code.set 6 .eqNat), encodeCode (sample.code.set 8 (.pushInt 2))]

#guard badBits.all fun bs => (fromBits bs).isNone

-- The first five pass general Wasm validation, including a pair with an
-- unreachable arm. The false branch of an if can skip a trap.
private def rejected : List Bytes :=
  [nested.set 36 73, nested.set 40 0, compact.set 48 74,
   (nested.set 49 0).set 50 1, (compact.set 32 0).set 33 1,
   nested.dropLast, nested ++ [0], nested.set 0 1, nested.set 28 1,
   eager.set 35 1, compact.set 49 0xff]

#guard rejected.all fun b =>
  (lift b).isNone && (recompile 5 b).isNone && (check sample 5 b).isNone &&
    (Clamp.run b 0).isNone

private def pool := [other.emit .reordered, eager, nested, [], compact]

#guard Pareto.frontier (check sample 1) pool == []
#guard Pareto.frontier (check sample 3) pool == [nested]
#guard Pareto.frontier (check sample 4) pool == [nested, compact]
#guard Pareto.frontier (check sample 5) pool == [nested, compact]

private def inputs : List Int :=
  [-2147483648,-2147483647] ++ (List.range 256).map (fun (n : Nat) => (n : Int) - 128) ++
    [2147483646,2147483647]

private def report (p : Clamp) : IO Unit := do
  let some c := compile p.source | throw (IO.userError "compile")
  let bs := encodeCode c
  let some q := fromBits bs | throw (IO.userError "VM lift")
  let b := q.emit .nested
  let a := q.emit .eager
  let some dst := recompile 4 b | throw (IO.userError "Wasm lift")
  unless q == p && recompile 5 a == some dst && recompile 4 dst == some dst &&
      Pareto.frontier (check p 5) [a,b,dst] == [b,dst] do
    throw (IO.userError "frontier")
  let mut values := #[]
  for x in inputs do
    let some (.inl (.ok (.int v))) := runEncoded 5 11 [.int x] bs
      | throw (IO.userError "VM")
    unless p.value x == v && [a,b,dst].all (fun mod => Clamp.run mod x == some v) &&
        (p.tree .nested).execute x 2 == some v && (p.tree .eager).execute x 4 == none &&
        (p.tree .reordered).execute x 4 == some v do
      throw (IO.userError "outcome")
    values := values.push v
  IO.println s!"[{p.lo},{p.hi},{bs.map Bool.toNat},{b},{a},{dst},{values.toList}]"

end RecompileClampTests

open RecompileClampTests

def main : IO Unit := do
  let cuts : List Int := [-64,-63,-1,0,1,62,63]
  for l in cuts do
    for h in cuts do
      if let some p := make l h then report p
  IO.println s!"{rejected}"
