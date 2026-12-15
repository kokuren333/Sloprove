import AxiomLang.RecompilePrefix

/-! # Certificates for typed addition prefixes and arbitrary continuations -/

open AxiomVM Recompile Recompile.IntSum

namespace AxiomProofs.Recompile

theorem compile_source (t : IntSum) :
    compile t.source = some t.lower := by
  induction t with
  | lit => rfl
  | add l r hl hr => simp [source, compile, hl, hr, lower]

theorem lower_length (t : IntSum) :
    t.lower.length = 2 * t.adds + 1 := by
  induction t with
  | lit => rfl
  | add l r hl hr =>
    simp only [lower, adds, List.length_append, List.length_cons, List.length_nil, hl, hr]
    omega

private theorem scan_lower (t : IntSum) (tail : List Instr) (stack : List IntSum) :
    scan (t.lower ++ tail) stack = scan tail (t :: stack) := by
  induction t generalizing stack tail with
  | lit => rfl
  | add l r hl hr =>
    rw [lower, List.append_assoc, List.append_assoc, hl, hr]
    rfl

theorem lift_lower (t : IntSum) : liftCode t.lower = some t := by
  have h := scan_lower t [] []
  rw [List.append_nil] at h
  rw [liftCode, h]
  rfl

/-- Reconstruct the instructions contributing to a parser stack,
oldest expression first. Used only in the proof. -/
private def flattenStack : List IntSum → List Instr
  | [] => []
  | t :: stack => flattenStack stack ++ t.lower

private theorem readOp_sound {i : Instr} {s s' : List IntSum}
    (h : readOp i s = some s') :
    flattenStack s' = flattenStack s ++ [i] := by
  unfold readOp at h
  split at h
  · cases h
    rfl
  · cases h
    simp [flattenStack, lower, List.append_assoc]
  · contradiction

private theorem scan_sound {code : List Instr} {s s' : List IntSum}
    (h : scan code s = some s') :
    flattenStack s' = flattenStack s ++ code := by
  induction code generalizing s with
  | nil =>
    cases h
    simp
  | cons i rest ih =>
    obtain ⟨mid, hop, hrest⟩ := Option.bind_eq_some_iff.mp h
    rw [ih hrest, readOp_sound hop, List.append_assoc]
    rfl

theorem lower_lift {code : List Instr} {t : IntSum} (h : liftCode code = some t) :
    t.lower = code := by
  unfold liftCode at h
  split at h
  · rename_i x hx
    cases h
    simpa [flattenStack] using scan_sound hx
  · contradiction

/-- The VM returns the source value over an arbitrary stack and leaves
exactly the requested residual fuel for the rest of the program. -/
theorem exec_lower (t : IntSum) (tail : List Instr) (env s : List Value)
    (k : Nat) {m : Nat} (hs : s.length + t.depth ≤ m) :
    exec m env (k + t.lower.length) (t.lower ++ tail) s =
      exec m env k tail (.int (t.source.eval .nil) :: s) := by
  induction t generalizing s tail k with
  | lit n =>
    rw [depth] at hs
    simp [lower, exec, step, source, AxiomLang.Expr.eval, show s.length < m by omega]
  | add l r hl hr =>
    rw [depth] at hs
    simp only [lower, List.append_assoc, List.length_append]
    have hrBound : (Value.int (l.source.eval .nil) :: s).length + r.depth ≤ m := by
      rw [List.length_cons]
      omega
    have hf : k + (l.lower.length + (r.lower.length + [Instr.add].length)) =
        k + 1 + r.lower.length + l.lower.length := by
      simp only [List.length_cons, List.length_nil]
      omega
    rw [hf, hl _ s _ (by omega), hr _ _ _ hrBound]
    rfl

theorem exec_foldPrefix (t : IntSum) (tail : List Instr) (env s : List Value)
    (k : Nat) {m : Nat} (hs : s.length + t.depth ≤ m) :
    exec m env (k + t.lower.length) (t.lower ++ tail) s =
      exec m env (k + 1) (.pushInt (t.source.eval .nil) :: tail) s := by
  have hd : 1 ≤ t.depth := by cases t <;> simp only [depth] <;> omega
  rw [exec_lower t tail env s k hs]
  simp [exec, step, show s.length < m by omega]

theorem optimizePrefix_none_iff (n m fuel : Nat) (bits : List Bool) :
    optimizePrefix n m fuel bits = none ↔ decodeCode bits = none := by
  simp [optimizePrefix]

/-- A cut at the end of any compiled sum triggers the rewrite when the
original prefix fits. The continuation need not fit. -/
theorem optimizePrefix_lower (t : IntSum) (tail : List Instr) (k : Nat)
    {m : Nat} (hs : t.depth ≤ m) :
    optimizePrefix t.lower.length m (k + t.lower.length) (encodeCode (t.lower ++ tail)) =
      some (encodeCode (.pushInt (t.source.eval .nil) :: tail), k + 1) := by
  have hf : k + t.lower.length - 2 * t.adds = k + 1 := by rw [lower_length]; omega
  simp [optimizePrefix, decodeCode_encodeCode, lift_lower, hs, hf]

theorem optimizePrefix_spec {n m fuel remaining : Nat} {bits out : List Bool}
    (h : optimizePrefix n m fuel bits = some (out, remaining)) :
    (out = bits ∧ remaining = fuel) ∨
    ∃ (t : IntSum) (tail : List Instr) (k : Nat),
      bits = encodeCode (t.lower ++ tail) ∧ n = t.lower.length ∧ t.depth ≤ m ∧
      fuel = k + t.lower.length ∧
      out = encodeCode (.pushInt (t.source.eval .nil) :: tail) ∧ remaining = k + 1 := by
  obtain ⟨code, hd, heq⟩ := Option.map_eq_some_iff.mp h
  split at heq
  · rename_i t ht
    split at heq
    · rename_i bounds
      obtain ⟨hn, hs, hf⟩ := bounds
      cases heq
      have hl := lower_lift ht
      have hlen : t.lower.length = n := by rw [hl, List.length_take, Nat.min_eq_left hn]
      right
      refine ⟨t, code.drop n, fuel - n, ?_, hlen.symm, hs, by omega, rfl, ?_⟩
      · rw [hl, List.take_append_drop, encodeCode_decodeCode hd]
      · have := lower_length t
        omega
    · cases heq
      exact .inl ⟨rfl, rfl⟩
  · cases heq
    exact .inl ⟨rfl, rfl⟩

/-- No caller-side budget or typing assumptions. Use the returned fuel
with the original stack bound. Decode errors, traps and exhaustion agree. -/
theorem runEncoded_optimizePrefix (n m fuel : Nat) (env : List Value) (bits : List Bool) :
    (optimizePrefix n m fuel bits).bind (fun p => runEncoded m p.2 env p.1) =
      runEncoded m fuel env bits := by
  cases h : optimizePrefix n m fuel bits with
  | none =>
    rw [runEncoded, (optimizePrefix_none_iff _ _ _ _).mp h]
    rfl
  | some p =>
    obtain ⟨out, remaining⟩ := p
    rcases optimizePrefix_spec h with ⟨rfl, rfl⟩ | ⟨t, tail, k, rfl, _, hs, rfl, rfl, rfl⟩
    · rfl
    · have hs' : ([] : List Value).length + t.depth ≤ m := by simpa using hs
      simp only [Option.bind_some, runEncoded_encodeCode, run, exec_foldPrefix t tail env [] k hs']

private theorem bits_append (a b : List Instr) :
    (encodeCode (a ++ b)).length = (encodeCode a).length + (encodeCode b).length := by
  simp [encodeCode, List.flatMap_append]

private theorem bits_lit (v : Int) :
    (encodeCode [.pushInt v]).length = v.natAbs + 6 := by
  cases v <;> simp [encodeCode, encodeInstr, encodeInt, encodeNat_length]

/-- Unary magnitudes satisfy the triangle inequality, so cancellation
can improve on the ten bits saved per internal node. -/
theorem lower_bits (t : IntSum) :
    (t.source.eval .nil : Int).natAbs + 6 + 10 * t.adds ≤ (encodeCode t.lower).length := by
  induction t with
  | lit n =>
    rw [lower, bits_lit]
    exact Nat.le_refl _
  | add l r hl hr =>
    have hab := Int.natAbs_add_le (l.source.eval .nil) (r.source.eval .nil)
    rw [lower, bits_append, bits_append, show (encodeCode [.add]).length = 4 by rfl,
      adds, source, AxiomLang.Expr.eval]
    omega

theorem optimizePrefix_savings {n m fuel remaining : Nat} {bits out : List Bool}
    (h : optimizePrefix n m fuel bits = some (out, remaining)) (changed : out ≠ bits) :
    ∃ src dst, decodeCode bits = some src ∧ decodeCode out = some dst ∧
      3 ≤ n ∧ dst.length + (n - 1) = src.length ∧ remaining + (n - 1) = fuel ∧
      out.length + 10 * (n / 2) ≤ bits.length := by
  rcases optimizePrefix_spec h with ⟨heq, _⟩ | ⟨t, tail, k, rfl, rfl, _, rfl, rfl, rfl⟩
  · exact (changed heq).elim
  refine ⟨_, _, decodeCode_encodeCode _, decodeCode_encodeCode _, ?_⟩
  have hpos : 1 ≤ t.adds := by
    cases t with
    | lit => exact (changed rfl).elim
    | add => simp [adds]
  have ht := lower_bits t
  have hlen := lower_length t
  rw [List.length_append, List.length_cons,
    show Instr.pushInt (t.source.eval .nil) :: tail =
      [Instr.pushInt (t.source.eval .nil)] ++ tail by rfl,
    bits_append, bits_lit, bits_append]
  omega

end AxiomProofs.Recompile
