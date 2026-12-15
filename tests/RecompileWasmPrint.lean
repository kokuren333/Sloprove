import AxiomProofs.RecompileWasmPrint

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide
open AxiomProofs.Recompile.Wasm.Wide.Print (original)

namespace RecompileWasmPrintTests

private def policy : Contract := ⟨41, 8192, true, false⟩

private def tree (left : Bool) (a b : Int) (n : Nat) : IntSum :=
  (List.range n).foldl (fun t _ =>
    if left then .add t (.lit b) else .add (.lit b) t) (.lit a)

private def zeros (left : Bool) := (Print.pack (tree left 0 0 40)).1
private def full := (Print.pack (tree true 64 (-1) 40)).1
private def low : Contract := ⟨40, 0, true, false⟩

#guard (zeros true).length == 154 && (zeros false).length == 154
#guard Print.recompile low 81 (zeros true) == some (frame [65,0], 1)
#guard Print.recompile low 81 (zeros false) == none
#guard Print.recompile {low with maxStack := 41} 81 (zeros false) == some (frame [65,0], 1)
#guard Print.recompile policy 80 full == none
#guard Print.recompile {policy with maxAbs := 63} 81 full == none
#guard Print.recompile {policy with observeSteps := true} 81 full == none
#guard Print.recompile {policy with allowReplacement := false} 81 full == none
#guard (Print.parse full).2 == 124 && (Print.parse (full.set 0 1)).2 == 124
#guard (Print.parse (full ++ [0])).2 == 0
#guard Print.recompile policy 84 full == some (frame [65,24], 4)

private def vm (code : List Instr) (fuel : Nat) (v : Int) : IO Unit := do
  match runEncoded policy.maxStack fuel [] (encodeCode code) with
  | some (.inl (.ok (.int x))) => unless x == v do throw (IO.userError "VM value")
  | _ => throw (IO.userError "VM failure")

private def check (b : Bytes) (expected : Option Int) : IO Unit := do
  let (u, nodes) := Print.lift b
  let (v, oldNodes) := Scan.lift b
  let out := Print.recompile policy 84 b
  let cost := (Print.parse b).2
  let raw := if b.length ≤ 155 then (Scan.read (b.drop 31) [] 41).1 else none
  let before := (raw.map fun t => (original t).2).getD 0
  unless u.map IntSum.lower == v.map IntSum.lower && nodes == oldNodes &&
      out == Scan.recompile policy 84 b && Wide.run b == expected &&
      out.isSome == expected.isSome && cost ≤ 124 do
    throw (IO.userError "validation mismatch")
  let some (dst, f) := out
    | IO.println s!"[{b},{before},{cost},[],0]"
      return
  let some t := u | throw (IO.userError "missing input")
  let some w := (Print.lift dst).1 | throw (IO.userError "missing output")
  let some x := expected | throw (IO.userError "unexpected success")
  let some code := compile t.source | throw (IO.userError "compile")
  unless code == t.lower && t.source.eval .nil == x && Wide.run dst == some x &&
      f + nodes == 85 && Print.recompile policy f dst == out do
    throw (IO.userError "source or fuel mismatch")
  vm code 84 x
  vm w.lower f x
  IO.println s!"[{b},{before},{cost},{dst},{f}]"

end RecompileWasmPrintTests

open RecompileWasmPrintTests

def main : IO Unit := do
  for (a,b) in ([(0,0), (64,-1), (-65,1), (63,1), (-64,-1), (64,-65)] : List (Int × Int)) do
    for n in [:(if b == -65 then 31 else 41)] do
      for left in [true,false] do
        let t := tree left a b n
        let (bytes,cost) := Print.pack t
        let (ops,old) := original t
        unless emit t == some bytes && ops == bytes.drop 31 && cost + 31 == bytes.length &&
            old ≥ cost + (cost - 1) + 6*n do throw (IO.userError "printer mismatch")
        check bytes (some (a + n * b))
  for b in [full.set 0 1, full.set 27 126, full.set 29 124, full.dropLast,
      full ++ [0], frame [65,152,0], frame [65,128,192,0,65,127,106], frame [106],
      frame [65,0,65,0], frame [65,128]] do
    check b none
  check (triple 8192) (some 8192)
  check (full.set 32 193) (some 25)
