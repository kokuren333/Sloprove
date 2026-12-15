import AxiomLang.RecompileWasmScan

/-! # Diagnostics for the bounded Wasm sum exit -/

open AxiomVM

namespace Recompile.Wasm.Wide.Diagnostic

inductive LiftError where
  | tooLong
  | frame
  | unsupported (bodyOffset : Nat) (opcode : UInt8)
  | syntax
deriving DecidableEq, Repr

inductive Fault where
  | fuel
  | trap (reason : Trap)
  | magnitude (actual : Nat)
deriving DecidableEq, Repr

inductive Refusal where
  | policy
  | grammar (why : LiftError)
  | instruction (index : Nat) (why : Fault)
  | invalid
deriving DecidableEq, Repr

/-- Lexical explanation only, after lift fails. Skip immediate digits even
when they spell opcodes. Stop at a broken or too-wide literal or early end. -/
def locate : Bytes → Nat → LiftError
  | [], _ => .syntax
  | 65 :: d :: tail, n =>
    if d.toNat < 128 then locate tail (n + 2)
    else match tail with
      | hi :: rest => if hi.toNat < 128 then locate rest (n + 3) else .syntax
      | [] => .syntax
  | 106 :: tail, n => locate tail (n + 1)
  | op :: _, n =>
    if op = 65 ∨ op = 11 then .syntax else .unsupported n op

def explain (b : Bytes) : LiftError :=
  if (b.take 156).length ≤ 155 then
    let ops := (b.drop 31).dropLast
    if frame ops = b then locate ops 0 else .frame
  else .tooLong

def diagnoseLift (b : Bytes) : Except LiftError IntSum :=
  match (Scan.lift b).1 with
  | some t => .ok t
  | none => .error (explain b)

/-- Internal loop, starting with a checked stack. Index zero is the first
lowered instruction. A failed magnitude check belongs to its producer. -/
def loop (c : Contract) : Nat → List Instr → DStack → Nat → Except Refusal (Int × Nat)
  | fuel, [], s, _ =>
    match s.vals with
    | [.int v] => .ok (v, fuel)
    | _ => .error .invalid
  | 0, _ :: _, _, n => .error (.instruction n .fuel)
  | fuel + 1, i :: rest, s, n =>
    if sumOp i then
      match stepD c.maxStack [] i s with
      | .error e => .error (.instruction n (.trap e))
      | .ok next =>
        match next.vals with
        | .int v :: _ =>
          if v.natAbs ≤ c.maxAbs then loop c fuel rest next (n + 1)
          else .error (.instruction n (.magnitude v.natAbs))
        | _ => .error .invalid
    else .error .invalid

def diagnoseReplay (c : Contract) (fuel : Nat) (t : IntSum) : Except Refusal (Int × Nat) :=
  loop c fuel t.lower (DStack.ofList []) 0

def diagnose (c : Contract) (fuel : Nat) (b : Bytes) : Except Refusal Request :=
  if c.allowReplacement && !c.observeSteps then
    match diagnoseLift b with
    | .error why => .error (.grammar why)
    | .ok t =>
      match diagnoseReplay c fuel t with
      | .error e => .error e
      | .ok (v,k) =>
        match encode v with
        | some out => .ok (out, k + 1)
        | none => .error .invalid
  else .error .policy

end Recompile.Wasm.Wide.Diagnostic
