import AxiomLang.RecompileWasmScan

/-! # Canonical Wasm payloads built from the end

Count logical byte cells for instructions and the end byte. The running
count supplies both size fields without a length pass over the payload.
-/

namespace Recompile.Wasm.Wide.Print

abbrev Output := Bytes × Nat

def put (b : UInt8) (p : Output) : Output := (b :: p.1, p.2 + 1)

def putLit (x : Int) (p : Output) : Output :=
  if small x then put 65 (put (digit x) p)
  else put 65 (put (cont x) (put (digit (x / 128)) p))

def write : IntSum → Output → Output
  | .lit x, p => putLit x p
  | .add l r, p => write l (write r (put 106 p))

def payload (t : IntSum) : Output := write t (put 11 ([], 0))

/-- Internal narrow reserialization only. Admission still compares every byte. -/
def pack (t : IntSum) : Output :=
  let p := payload t
  (header ++ UInt8.ofNat (p.2 + 3) :: 1 :: UInt8.ofNat (p.2 + 1) :: 0 :: p.1, p.2)

/-- Retain the scanner's result and separately report narrow payload work,
including a complete tree whose frame comparison fails. -/
def parse (b : Bytes) : Scan.Result × Nat :=
  if (b.take 156).length ≤ 155 then
    let p := Scan.read (b.drop 31) [] 41
    match p.1 with
    | none => (p, 0)
    | some t =>
      let out := pack t
      ((if out.1 = b then some t else none, p.2), out.2)
  else ((none, 0), 0)

def lift (b : Bytes) : Scan.Result :=
  let p := (parse b).1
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

end Recompile.Wasm.Wide.Print
