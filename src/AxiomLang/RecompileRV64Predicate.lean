import AxiomLang.RecompileRV64Schedule
import AxiomLang.CheckerCost

/-! Offline admission of one pure AxiomLang predicate. Only the source bytes
come from the proposer. Requests and the selector belong to the caller. -/

open AxiomLang Recompile.RV64.Adaptive
open Recompile.Wasm (Bytes)

namespace Recompile.RV64.Predicate

/-- Version 1, sign-extended i32 in slot zero, one ASCII decimal digit. -/
def encode (d : Fin 10) : Bytes :=
  [49, 58, 105, 51, 50, 58, 120, 60, UInt8.ofNat (48 + d.val)]

def raw (d : Fin 10) : Raw := .lt (.var 0) (.litInt d.val)

/-- The tenth byte detects every suffix. Never scan an unbounded buffer. -/
def decode (b : Bytes) : Option Raw :=
  let n := (b[8]?.getD 0).toNat - 48
  if h : n < 10 then
    let d := (⟨n,h⟩ : Fin 10)
    if b.take 10 = encode d then some (raw d) else none
  else none

abbrev Test := Expr [.int] .bool

/-- The caller fixes the comparison separately from the decimal decoder. -/
def checkIntent (b : Bytes) : Option Test := do
  let r ← decode b
  let e ← expect .bool (infer [.int] r)
  guard (e.erase = r ∧ r = .lt (.var 0) (.litInt 7))
  return e

def lower (e : Test) : Expr [.int] .int := .ite e (.litInt 1) (.litInt 0)

/-- Recover the shared mask from the actual compiled and encoded expression. -/
def build (b : Bytes) : Option Mask := do
  let e ← checkIntent b
  let code ← AxiomVM.compile (lower e)
  Mask.fromBits (AxiomVM.encodeCode code)

/-- Recheck source and all call contracts before the first execution. -/
def ready (b : Bytes) (qs : List Request) : Bool :=
  !qs.isEmpty && decide ((qs.take 9).length ≤ 8) &&
    decide (build b = some mask) && qs.all eligible

/-- No partial publication. Refusal retains even a warm or hot selector.
A late veto within an accepted batch belongs to Adaptive.step. -/
def replay (s : State) (b : Bytes) (qs : List Request) : State × Option (List Report) :=
  if ready b qs then
    let rs := trace s qs
    ((rs.getLast?.map Report.next).getD s, some rs)
  else (s, none)

end Recompile.RV64.Predicate
