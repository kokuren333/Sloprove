import AxiomVM.Encoding

/-! # Constant addition on AxiomVM bitstreams

Only a complete three-instruction program is folded. A suffix could observe
the extra fuel. The VM's addition consumes two integers and traps on naturals.
-/

open AxiomVM

namespace Recompile

def foldAdd : List Instr → List Instr
  | [.pushInt a, .pushInt b, .add] => [.pushInt (a + b)]
  | code => code

/-- Decode the entire stream before rewriting, including any trailing bits. -/
def optimize (bits : List Bool) : Option (List Bool) :=
  (decodeCode bits).map fun code => encodeCode (foldAdd code)

end Recompile

open Recompile

namespace AxiomProofs.Recompile

theorem optimize_encodeCode (code : List Instr) :
    optimize (encodeCode code) = some (encodeCode (foldAdd code)) := by
  simp [optimize, decodeCode_encodeCode]

theorem optimize_none_iff (bits : List Bool) :
    optimize bits = none ↔ decodeCode bits = none := by
  simp [optimize]

theorem optimize_intAdd (a b : Int) :
    optimize (encodeCode [.pushInt a, .pushInt b, .add]) =
      some (encodeCode [.pushInt (a + b)]) :=
  optimize_encodeCode _

theorem optimize_natAdd (a b : Nat) :
    optimize (encodeCode [.pushNat a, .pushNat b, .add]) =
      some (encodeCode [.pushNat a, .pushNat b, .add]) :=
  optimize_encodeCode _

theorem runEncoded_intAdd (a b : Int) (env : List Value) {maxStack fuel : Nat}
    (hs : 2 ≤ maxStack) (hf : 3 ≤ fuel) :
    runEncoded maxStack fuel env (encodeCode [.pushInt a, .pushInt b, .add]) =
      some (.inl (.ok (.int (a + b)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  simp [runEncoded_encodeCode, run, exec, step, exec_nil,
    show 0 < maxStack by omega, show 1 < maxStack by omega]

theorem runEncoded_pushInt (v : Int) (env : List Value) {maxStack fuel : Nat}
    (hs : 1 ≤ maxStack) (hf : 1 ≤ fuel) :
    runEncoded maxStack fuel env (encodeCode [.pushInt v]) =
      some (.inl (.ok (.int v))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  simp [runEncoded_encodeCode, run, exec, step, exec_nil, show 0 < maxStack by omega]

/-- The analogous natural-number rewrite would turn a trap into a value. -/
theorem natAdd_counterexample (a b : Nat) (env : List Value) {maxStack fuel : Nat}
    (hs : 2 ≤ maxStack) (hf : 3 ≤ fuel) :
    runEncoded maxStack fuel env (encodeCode [.pushNat a, .pushNat b, .add]) =
      some (.inl (.error .typeMismatch)) ∧
    runEncoded maxStack fuel env (encodeCode [.pushNat (a + b)]) =
      some (.inl (.ok (.nat (a + b)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  simp [runEncoded_encodeCode, run, exec, step,
    show 0 < maxStack by omega, show 1 < maxStack by omega]

/-- The bounds suffice for the only changed program. All other streams
retain their original result, including decode failure, traps and exhaustion. -/
theorem runEncoded_optimize (bits : List Bool) (env : List Value) {maxStack fuel : Nat}
    (hs : 2 ≤ maxStack) (hf : 3 ≤ fuel) :
    (optimize bits).bind (runEncoded maxStack fuel env) =
      runEncoded maxStack fuel env bits := by
  cases h : decodeCode bits with
  | none => simp [optimize, runEncoded, h]
  | some code =>
    rw [← encodeCode_decodeCode h, optimize_encodeCode, Option.bind_some]
    unfold foldAdd
    split
    · rw [runEncoded_intAdd _ _ _ hs hf, runEncoded_pushInt _ _ (by omega) (by omega)]
    · rfl

private theorem pushInt_length (v : Int) :
    (encodeInstr (.pushInt v)).length = v.natAbs + 6 := by
  cases v <;> simp [encodeInstr, encodeInt, encodeNat_length]

/-- Each changed stream loses exactly two instructions and at least ten bits.
Opposite signs can shorten the unary magnitude further. -/
theorem optimize_savings {bits out : List Bool}
    (h : optimize bits = some out) (changed : out ≠ bits) :
    ∃ src dst, decodeCode bits = some src ∧ decodeCode out = some dst ∧
      dst.length + 2 = src.length ∧ out.length + 10 ≤ bits.length := by
  obtain ⟨code, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← encodeCode_decodeCode hd] at changed ⊢
  refine ⟨code, foldAdd code, decodeCode_encodeCode _, decodeCode_encodeCode _, ?_⟩
  unfold foldAdd at changed
  split at changed
  · rename_i a b
    have hab := Int.natAbs_add_le a b
    have hadd : (encodeInstr .add).length = 4 := rfl
    constructor
    · rfl
    · simp only [foldAdd, encodeCode, List.flatMap_cons, List.flatMap_nil,
        List.length_append, List.length_nil, pushInt_length, hadd]
      omega
  · exact (changed rfl).elim

end AxiomProofs.Recompile
