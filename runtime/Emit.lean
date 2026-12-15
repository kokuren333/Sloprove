import AxiomProofs.RecompileRV64
import AxiomLang.Surface

open Recompile Recompile.RV64

def spec : Mask := ⟨7, rfl⟩
def reference := emit spec .pair
def candidate := emit spec .single

theorem admission : recompile reference false 2 = some (candidate, 1) := by decide
open AxiomProofs.Recompile.RV64 in
theorem approved : ∃ p f k, Meets p f false reference 2 k ∧ Meets p f false candidate 1 k := by
  obtain ⟨p,f,k,_,_,_,a,b,_,_⟩ := recompile_sound admission
  exact ⟨p,f,k,a,b⟩
example : recompile reference true 2 = some (reference, 2) := by decide
example : recompile reference false 1 = none := by decide
example : recompile (reference ++ [0]) false 2 = none := by decide
example : recompile reference false 2 ≠ some (emit ⟨8,rfl⟩ .single, 1) := by decide

-- Decision oracle for the optional proposal experiment. A rejection with
-- insufficient source fuel means no execution, not permission to retry.
def decision (live : Bool) (fuel : Nat) : String :=
  match recompile reference live fuel with
  | none => "refuse"
  | some (b, _) => if b == candidate then "replace" else "keep"

#guard decision false 0 == "refuse"
#guard decision false 2 == "replace"
#guard decision true 4 == "keep"

-- OS policy: a job enters the low-credit window with 6 or fewer turns left.
def approveText (text : String) : Option Mask := do
  let ["COUNT_LT", n] := text.splitOn " " | none
  let k ← n.toInt?
  guard (toString k = n)
  let p ← Mask.ofCut k
  guard (p = spec)
  return p

#guard (approveText "COUNT_LT 6").isNone
#guard (approveText "COUNT_LT 7 extra").isNone
#guard (approveText "COUNT_LT 7") == some spec

-- The existing monitor body selects one pure AxiomLang expression.
-- Neither register choices nor guest commands are proposal fields.
def monitorRaw (k : Int) : AxiomLang.Raw :=
  .ite (.lt (.var 0) (.litInt k)) (.litInt 1) (.litInt 0)

theorem approved_monitor {text : String} {p : Mask} (ok : approveText text = some p) :
    p = spec ∧
    AxiomLang.infer [.int] (monitorRaw p.cut) = some ⟨.int, spec.source⟩ ∧
    emit p .pair = reference ∧
    recompile (emit p .pair) false 2 = some (candidate, 1) := by
  have eq : p = spec := by
    simp [approveText, guard] at ok
    split at ok <;> simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, _, h⟩ := ok
    exact h
  subst p
  exact ⟨rfl, rfl, rfl, admission⟩

theorem low_credit (x : Int) : spec.value x = if x ≤ 6 then 1 else 0 := by
  rw [AxiomProofs.Recompile.Mask.value_eq]
  have h : x < spec.cut ↔ x ≤ 6 := by change x < 7 ↔ _; omega
  simp only [h]

-- Observe each form separately. The probe itself has live scratch and
-- must never be a site for the dead-scratch replacement.
theorem probe_registers (x : Int) (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    let bit := word (if x ≤ 6 then 1 else 0)
    exec reference 2 (word x) (word 101) = some (bit, word 7, 0) ∧
    exec candidate 1 (word x) (word (-103)) = some (bit, word (-103), 0) := by
  dsimp only
  rw [← low_credit x]
  exact ⟨AxiomProofs.Recompile.RV64.exec_emit spec .pair x lo hi (word 101) 0,
         AxiomProofs.Recompile.RV64.exec_emit spec .single x lo hi (word (-103)) 0⟩

def main (args : List String) : IO Unit := do
  if args == ["--decisions"] then
    for live in [false,true] do
      for fuel in [0,2,4,8] do
        IO.println s!"{live} {fuel} {decision live fuel}"
    return

  let [text] := args | throw (IO.userError "one policy required")
  let some p := approveText text | throw (IO.userError "policy refused")
  let src := emit p .pair
  let some (dst,1) := recompile src false 2 | throw (IO.userError "no plan")
  IO.println s!"BLOCKS {src} {dst}"
