import AxiomLang.RecompileWasmMeter

/-! # A leaf budget for lifting closed Wasm sums

Charge one per constructed postfix node, even on failure. Only a push
consumes a leaf. Reductions are still possible after the last push.
-/

namespace Recompile.Wasm.Wide.Scan

abbrev Result := Option IntSum × Nat

def charge (p : Result) : Result := (p.1, p.2 + 1)

def read : Bytes → List IntSum → Nat → Result
  | 65 :: b :: rest, s, q =>
    if q = 0 then (none, 0)
    else if b.toNat < 128 then charge (read rest (.lit (sign7 b) :: s) (q - 1))
    else match rest with
      | hi :: tail =>
        if hi.toNat < 128 then
          charge (read tail (.lit ((b.toNat : Int) - 128 + 128 * sign7 hi) :: s) (q - 1))
        else (none, 0)
      | [] => (none, 0)
  | 106 :: rest, r :: l :: s, q => charge (read rest (.add l r :: s) q)
  | [11], [x], _ => (some x, 0)
  | _, _, _ => (none, 0)

/-- Preserve exact spelling, including header, lengths and end. The leaf
budget and immediate widths imply signed i32 safety without evaluating
each subtree during reserialization. -/
def parse (b : Bytes) : Result :=
  if (b.take 156).length ≤ 155 then
    let p := read (b.drop 31) [] 41
    (p.1.filter (fun t => decide (frame (body t) = b)), p.2)
  else (none, 0)

/-- Count the standalone wide literal as one node on success. -/
def lift (b : Bytes) : Result :=
  let p := parse b
  match p.1 with
  | some _ => p
  | none =>
    match readWide b with
    | some v => (some (.lit v), p.2 + 1)
    | none => p

def recompile (c : Contract) (fuel : Nat) (b : Bytes) : Option Request := do
  guard (c.allowReplacement && !c.observeSteps)
  let t ← (lift b).1
  let (v, k) ← (Meter.loop c fuel t.lower (AxiomVM.DStack.ofList [])).1
  let out ← encode v
  return (out, k + 1)

end Recompile.Wasm.Wide.Scan
