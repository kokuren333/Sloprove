import AxiomLang.RecompileWasmZero

/-! Two nonempty writes in a synthetic 16-byte memory. -/

namespace ZeroReplay
open Recompile.Wasm.Zero

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  zero : Bool
  fresh : Bool
  clean : Bool
  indexed : Bool

def Row.facts (r : Row) : Evidence := ⟨r.fresh, true, !r.indexed⟩
def Row.host (r : Row) : Memory := fun _ => if r.clean then 0 else 7
def Row.prior (r : Row) : List Segment := [⟨r.a, List.replicate r.b 5⟩]
def Row.last (r : Row) : Segment := ⟨r.c, List.replicate r.d (if r.zero then 0 else 1)⟩

def Row.allowed (r : Row) : Bool :=
  check (some r.facts) 16 r.host r.prior r.last

def Row.accept (r : Row) (proposal : Bool) : Bool := proposal && r.allowed

end ZeroReplay

/-- Only the two bounded descriptor tables enter Lean. -/
def main : IO Unit := do
  let input ← IO.getStdin
  for _ in [:2] do
    for _ in [:12] do
      let line ← input.getLine
      let [some a, some b, some c, some d, some z, some f, some h, some i] :=
          (line.trimAsciiEnd.toString.splitOn " ").map String.toNat?
        | throw (IO.userError "bad row")
      unless b > 0 && d > 0 && [a,b,c,d].all (· ≤ 32) && [z,f,h,i].all (· ≤ 1) do
        throw (IO.userError "bad field")
      let r : ZeroReplay.Row := ⟨a, b, c, d, z == 1, f == 1, h == 1, i == 1⟩
      IO.print (if r.allowed then "1" else "0")
    IO.println ""
