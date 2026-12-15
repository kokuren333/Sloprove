import AxiomProofs.RecompileWasmScan

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide

namespace RecompileWasmScanTests

private def policy : Contract := ⟨41, 8192, true, false⟩
private def pushes (n : Nat) : Bytes := (List.replicate n [65,127]).flatten
private def adds (n : Nat) : Bytes := List.replicate n 106
private def maxBody := [65,192,0] ++ pushes 40 ++ adds 40
private def full := frame maxBody
private def output := frame [65,24]
private def front := full.take 31
private def noEnd := front ++ pushes 42 ++ adds 40

#guard full.length == 155 && noEnd.length == 155
#guard (Scan.read (maxBody ++ [11]) [] 40).1.isNone
#guard (Scan.read (maxBody ++ [11]) [] 41).1.isSome
#guard (Scan.read (noEnd.drop 31) [] 62).2 == 82
#guard (Scan.read (pushes 62) [] 62).2 == 62
#guard (Scan.lift noEnd).2 == 41 && (Scan.lift noEnd).1.isNone
#guard (Scan.lift (front ++ pushes 62)).2 == 41
#guard Scan.recompile policy 84 full == some (output,4)
#guard Scan.recompile policy 80 full == none
#guard Scan.recompile {policy with maxStack := 40} 81 full == none
#guard Scan.recompile {policy with maxAbs := 63} 81 full == none
#guard Scan.recompile {policy with allowReplacement := false} 81 full == none
#guard Scan.recompile {policy with observeSteps := true} 81 full == none
#guard Scan.recompile policy 3 (frame [65,255,63,65,1,106]) == some (triple 8192,1)

private def check (b : Bytes) (expected : Option Request) (nodes : Nat) : IO Unit := do
  let (t, cost) := Scan.lift b
  let out := Scan.recompile policy 84 b
  unless t.map IntSum.lower == (Wide.lift b).map IntSum.lower && cost == nodes &&
      out == expected && out == Wide.recompile policy 84 b && t.isSome == out.isSome do
    throw (IO.userError "lift, quota or fuel mismatch")
  let some (dst, f) := out
    | IO.println s!"[{b},{cost},[],0]"
      return
  let some u := t | throw (IO.userError "missing tree")
  let some code := compile u.source | throw (IO.userError "compile")
  let some v := Wide.run dst | throw (IO.userError "result")
  unless code == u.lower && Wide.run b == some v && f + nodes == 85 &&
      Scan.recompile policy f dst == out do
    throw (IO.userError "replay or round trip")
  match runEncoded policy.maxStack 84 [] (encodeCode code) with
  | some (.inl (.ok (.int x))) => unless x == v do throw (IO.userError "VM value")
  | _ => throw (IO.userError "VM failure")
  IO.println s!"[{b},{cost},{dst},{f}]"

end RecompileWasmScanTests

open RecompileWasmScanTests

def main : IO Unit := do
  for n in [:62] do
    for k in [:n+2] do
      if 2*n + k ≤ 123 then
        let b := frame (pushes n ++ adds k)
        let (raw, before) := Scan.read (b.drop 31) [] 62
        unless before == n + min k (n-1) &&
            raw.map IntSum.lower == (readBody IntSum.lit IntSum.add (b.drop 31) []).map IntSum.lower do
          throw (IO.userError "uncapped baseline")
        let dst := if n == k+1 then some (frame [65, UInt8.ofNat (128-n)], 85-(n+k)) else none
        check b dst (if n > 41 then 41 else n + min k (n-1))
  check full (some (output,4)) 81
  check (triple 8192) (some (triple 8192,84)) 1
  for (b,cost) in [(noEnd,41), (front ++ pushes 62,41), (full.dropLast,81),
      (full ++ [0],0), (full.set 29 124,81), (full.set 0 1,81),
      (frame [65,152,0],1), (frame [65,128,192,0,65,1,106],0),
      (front ++ [65],0), (front ++ [65,128],0), (frame [65,128,128,128],0)] do
    check b none cost
