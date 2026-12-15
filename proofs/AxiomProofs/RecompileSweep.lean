import AxiomLang.RecompileSweep

/-! # Simulation and cost of the automatic sum pass -/

open AxiomVM Recompile

namespace AxiomProofs.Recompile

/-- Every in-budget compiled sum becomes one pending tree, regardless
of association, previous pending trees, or subsequent instructions. -/
theorem sweep_lower (t : IntSum) (tail : List Instr) (p : List IntSum)
    (k h : Nat) {m : Nat} (fits : h + t.depth ≤ m) :
    sweep m h (k + t.lower.length) (t.lower ++ tail) p =
      sweep m (h + 1) k tail (t :: p) := by
  induction t generalizing k h tail p with
  | lit v =>
    rw [IntSum.depth] at fits
    simp [IntSum.lower, sweep, nextHeight, fits, IntSum.readOp]
  | add l r hl hr =>
    rw [IntSum.depth] at fits
    simp only [IntSum.lower, List.append_assoc, List.length_append]
    have hf : k + (l.lower.length + (r.lower.length + [Instr.add].length)) =
        k + 1 + r.lower.length + l.lower.length := by
      simp only [List.length_cons, List.length_nil]
      omega
    rw [hf, hl _ _ _ h (by omega), hr _ _ _ (h + 1) (by omega)]
    simp [sweep, nextHeight, IntSum.readOp, show h + 1 ≤ m by omega]

theorem step_height {m : Nat} {env s s' : List Value} {i : Instr}
    (ok : step m env i s = .ok s') : s'.length = nextHeight s.length i := by
  unfold step at ok
  repeat' split at ok
  all_goals cases ok <;> simp [nextHeight]

def pendingValues (p : List IntSum) : List Value :=
  p.map fun t => .int (t.source.eval .nil)

private theorem exec_flush (p : List IntSum) (env s : List Value)
    (out : List Instr × Nat) {m : Nat} (bound : p.length + s.length ≤ m) :
    exec m env (flushSums p out).2 (flushSums p out).1 s =
      exec m env out.2 out.1 (pendingValues p ++ s) := by
  induction p generalizing out with
  | nil => simp [flushSums, emitSums, pendingValues]
  | cons t p ih =>
    rw [List.length_cons] at bound
    let v : Int := t.source.eval .nil
    have h := ih (.pushInt v :: out.1, out.2 + 1) (by omega)
    have hs : (pendingValues p ++ s).length < m := by simp [pendingValues]; omega
    simp only [flushSums, emitSums, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      Nat.add_succ, Nat.succ_add] at h ⊢
    rw [h, exec, step, ite_eq_left hs]
    rfl

private theorem readOp_step {m : Nat} {i : Instr} {p q : List IntSum}
    (env s : List Value) (fits : nextHeight (p.length + s.length) i ≤ m)
    (hop : IntSum.readOp i p = some q) :
    step m env i (pendingValues p ++ s) = .ok (pendingValues q ++ s) := by
  unfold IntSum.readOp at hop
  split at hop
  · cases hop
    simp only [nextHeight] at fits
    simp [step, pendingValues, IntSum.source, AxiomLang.Expr.eval, show p.length + s.length < m by omega]
  · cases hop
    rfl
  · contradiction

/-- Pending expressions represent values already on the source stack.
On success even the residual fuel agrees. No assumptions about the
types of incoming values or the availability of environment slots. -/
theorem exec_sweep (m fuel : Nat) (env s : List Value) (code : List Instr)
    (p : List IntSum) (bound : p.length + s.length ≤ m) :
    let out := sweep m (p.length + s.length) fuel code p
    exec m env out.2 out.1 s = exec m env fuel code (pendingValues p ++ s) := by
  induction code generalizing fuel s p with
  | nil => simp only [sweep]; exact exec_flush p env s ([], fuel) bound
  | cons i rest ih =>
    cases fuel with
    | zero => exact exec_flush p env s (i :: rest, 0) bound
    | succ f =>
      simp only [sweep]
      have hlen : (pendingValues p ++ s).length = p.length + s.length := by simp [pendingValues]
      split
      · rename_i q h
        split at h
        · rename_i fits
          have ok := readOp_step env s fits h
          have ht := step_height ok
          rw [hlen, List.length_append, show (pendingValues q).length = q.length by simp [pendingValues]] at ht
          rw [exec, ok, ← ht]
          exact ih f s q (by omega)
        · contradiction
      · rw [exec_flush p env s _ bound]
        simp only [exec]
        cases ok : step m env i (pendingValues p ++ s) with
        | error => rfl
        | ok s' =>
          have ht := step_height ok
          rw [hlen] at ht
          have hs := step_stack_bound (hlen ▸ bound : (pendingValues p ++ s).length ≤ m) ok
          rw [← ht]
          simpa [pendingValues] using ih f s' [] (by simpa using hs)

theorem optimizeAll_none_iff (m fuel : Nat) (bits : List Bool) :
    optimizeAll m fuel bits = none ↔ decodeCode bits = none := by
  simp [optimizeAll]

theorem runEncoded_optimizeAll (m fuel : Nat) (env : List Value) (bits : List Bool) :
    (optimizeAll m fuel bits).bind (fun p => runEncoded m p.2 env p.1) =
      runEncoded m fuel env bits := by
  cases hd : decodeCode bits with
  | none => simp [runEncoded, optimizeAll, hd]
  | some code =>
    have h := exec_sweep m fuel env [] code [] (by simp)
    simp only [pendingValues, List.map_nil, List.nil_append, List.length_nil, Nat.add_zero] at h
    rw [← encodeCode_decodeCode hd]
    simp only [optimizeAll, decodeCode_encodeCode, Option.map_some, Option.bind_some,
      runEncoded_encodeCode, run, h]

private theorem emit_cons (t : IntSum) (p : List IntSum) :
    emitSums (t :: p) = emitSums p ++ [.pushInt (t.source.eval .nil)] := by
  simp [emitSums]

private theorem bits_append_sweep (a b : List Instr) :
    (encodeCode (a ++ b)).length = (encodeCode a).length + (encodeCode b).length := by
  simp [encodeCode, List.flatMap_append]

private theorem bits_cons (i : Instr) (a : List Instr) :
    (encodeCode (i :: a)).length = (encodeInstr i).length + (encodeCode a).length := by
  simp [encodeCode]

private theorem bits_push (v : Int) :
    (encodeInstr (.pushInt v)).length = v.natAbs + 6 := by
  cases v <;> simp [encodeInstr, encodeInt, encodeNat_length]

/-- Savings are static. A rewritten region may lie beyond an early trap. -/
private def Savings (src dst : List Instr × Nat) : Prop :=
  ∃ n : Nat, dst.1.length + 2 * n = src.1.length ∧ dst.2 + 2 * n = src.2 ∧
    (encodeCode dst.1).length + 10 * n ≤ (encodeCode src.1).length ∧
    (n = 0 → dst.1 = src.1)

private theorem sweep_savings (m h fuel : Nat) (code : List Instr) (p : List IntSum) :
    Savings (flushSums p (code, fuel)) (sweep m h fuel code p) := by
  induction code generalizing h fuel p with
  | nil => simp only [sweep]; exact ⟨0, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
  | cons i rest ih =>
    cases fuel with
    | zero => exact ⟨0, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
    | succ f =>
      simp only [sweep]
      split
      · rename_i q hop
        have saved := ih (nextHeight h i) f q
        split at hop
        · unfold IntSum.readOp at hop
          split at hop
          · cases hop
            simpa [flushSums, emit_cons, List.append_assoc, IntSum.source,
              AxiomLang.Expr.eval, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using saved
          · rename_i r l ps fit
            cases hop
            obtain ⟨n, hlen, hf, hb, _⟩ := saved
            refine ⟨n + 1, ?_, ?_, ?_, by omega⟩
            · simp only [flushSums, emit_cons, List.length_append, List.length_cons,
                List.length_nil] at hlen ⊢
              omega
            · simp only [flushSums, List.length_cons] at hf ⊢
              omega
            · have hab := Int.natAbs_add_le (l.source.eval .nil) (r.source.eval .nil)
              simp only [flushSums, emit_cons, bits_append_sweep, bits_cons, bits_push,
                IntSum.source, AxiomLang.Expr.eval, show (encodeInstr .add).length = 4 by rfl,
                show (encodeCode []).length = 0 by rfl] at hb ⊢
              omega
          · contradiction
        · contradiction
      · obtain ⟨n, hlen, hf, hb, heq⟩ := ih (nextHeight h i) f []
        simp only [flushSums, show emitSums [] = [] by rfl, List.nil_append,
          List.length_nil, Nat.add_zero] at hlen hf hb heq
        refine ⟨n, ?_, ?_, ?_, ?_⟩
        · simp only [flushSums, List.length_append, List.length_cons]
          omega
        · simp only [flushSums]
          omega
        · simp only [flushSums, bits_append_sweep, bits_cons]
          omega
        · intro hz
          simp only [flushSums, heq hz]

theorem optimizeAll_savings {m fuel remaining : Nat} {bits out : List Bool}
    (h : optimizeAll m fuel bits = some (out, remaining)) :
    ∃ src dst, ∃ n : Nat, decodeCode bits = some src ∧ decodeCode out = some dst ∧
      dst.length + 2 * n = src.length ∧ remaining + 2 * n = fuel ∧
      out.length + 10 * n ≤ bits.length ∧ (n = 0 ↔ out = bits) := by
  obtain ⟨code, hd, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  obtain ⟨n, hlen, hf, hb, hid⟩ := sweep_savings m 0 fuel code []
  simp only [flushSums, show emitSums [] = [] by rfl, List.nil_append, List.length_nil,
    Nat.add_zero] at hlen hf hb hid
  rw [← encodeCode_decodeCode hd]
  refine ⟨_, _, n, decodeCode_encodeCode _, decodeCode_encodeCode _, hlen, hf, hb, ?_⟩
  constructor
  · exact fun hz => congrArg encodeCode (hid hz)
  · intro same
    rw [same] at hb
    omega

end AxiomProofs.Recompile
