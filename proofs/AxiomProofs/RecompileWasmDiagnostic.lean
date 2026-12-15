import AxiomLang.RecompileWasmDiagnostic
import AxiomProofs.RecompileWasmScan

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide Recompile.Wasm.Wide.Diagnostic

namespace AxiomProofs.Recompile.Wasm.Wide.Diagnostic

/-- A prefix of supported lexical units up to the first foreign opcode.
No assertion about Wasm typing or canonicality of this prefix. -/
inductive Foreign (op : UInt8) : Bytes → Nat → Prop where
  | here {tail} : op ≠ 65 → op ≠ 106 → op ≠ 11 → Foreign op (op :: tail) 0
  | short {d : UInt8} {rest n} : d.toNat < 128 → Foreign op rest n →
      Foreign op (65 :: d :: rest) (n + 2)
  | long {d hi : UInt8} {rest n} : ¬d.toNat < 128 → hi.toNat < 128 → Foreign op rest n →
      Foreign op (65 :: d :: hi :: rest) (n + 3)
  | add {rest n} : Foreign op rest n → Foreign op (106 :: rest) (n + 1)

private theorem locate_sound {op : UInt8} {pos : Nat} (ops : Bytes) (base : Nat)
    (h : locate ops base = .unsupported pos op) :
    ∃ n, pos = base + n ∧ Foreign op ops n := by
  induction ops, base using locate.induct <;> rw [locate.eq_def] at h <;>
    simp only [*, ↓reduceIte, reduceCtorEq] at h <;> try contradiction
  case case2 d tail n lo ih =>
    obtain ⟨k, eq, fk⟩ := ih h
    exact ⟨_, by omega, .short lo fk⟩
  case case3 d n lo hi rest top ih =>
    obtain ⟨k, eq, fk⟩ := ih h
    exact ⟨_, by omega, .long lo top fk⟩
  case case6 tail n ih =>
    obtain ⟨k, eq, fk⟩ := ih h
    exact ⟨_, by omega, .add fk⟩
  case case8 x tail n _ ne hn =>
    cases h
    exact ⟨0, rfl, .here (fun e => hn (.inl e)) ne (fun e => hn (.inr e))⟩

theorem lift_eq (b : Bytes) : (diagnoseLift b).toOption = Wide.lift b := by
  unfold diagnoseLift
  rw [Scan.lift_eq]
  cases Wide.lift b <;> rfl

theorem unsupported_sound {b : Bytes} {pos : Nat} {op : UInt8}
    (h : diagnoseLift b = .error (.unsupported pos op)) :
    Wide.lift b = none ∧ ∃ ops, frame ops = b ∧ ops.length ≤ 123 ∧ Foreign op ops pos := by
  refine ⟨by rw [← lift_eq, h]; rfl, ?_⟩
  unfold diagnoseLift at h
  split at h <;> try contradiction
  simp only [Except.error.injEq, explain] at h
  split at h <;> try contradiction
  rename_i small
  split at h <;> try contradiction
  rename_i fr
  obtain ⟨k, eq, fk⟩ := locate_sound _ _ h
  rw [Nat.zero_add] at eq
  subst pos
  refine ⟨_, fr, ?_, fk⟩
  have len := congrArg List.length fr
  rw [frame_length] at len
  rw [List.length_take] at small
  omega

private theorem loop_eq (c : Contract) (fuel : Nat) (code : List Instr) (s : DStack) (n : Nat) :
    (loop c fuel code s n).toOption = (Meter.loop c fuel code s).1 := by
  induction code generalizing fuel s n with
  | nil => rw [loop, Meter.loop]; split <;> split <;> simp_all [Except.toOption]
  | cons i rest ih =>
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [loop, Meter.loop]
      split
      · cases stepD c.maxStack [] i s with
        | error => rfl
        | ok next =>
          dsimp only
          split
          · rename_i v _ he
            simp only [he, Meter.topOK, decide_eq_true_eq]
            split
            · exact ih _ _ _
            · rfl
          · rename_i bad
            have no : Meter.topOK c.maxAbs next.vals = false := by
              unfold Meter.topOK
              split <;> simp_all
            rw [no]
            rfl
      · rfl

theorem replay_eq (c : Contract) (fuel : Nat) (t : IntSum) :
    (diagnoseReplay c fuel t).toOption = replay c fuel t.lower [] := by
  unfold diagnoseReplay
  rw [loop_eq]
  exact Meter.loop_eq c fuel _ _ (DStack.ofList_wf []) rfl

theorem diagnose_eq (c : Contract) (fuel : Nat) (b : Bytes) :
    (diagnose c fuel b).toOption = Wide.recompile c fuel b := by
  unfold diagnose Wide.recompile
  rw [← lift_eq]
  simp only [guard]
  split
  · cases diagnoseLift b with
    | error => rfl
    | ok t =>
      simp only [Except.toOption, pure, Pure.pure, bind, Option.bind]
      rw [← replay_eq]
      cases diagnoseReplay c fuel t with
      | error => rfl
      | ok r => simp only [Except.toOption]; cases encode r.1 <;> rfl
  · rfl

/-- Observe the original VM directly. Magnitude is a hosted rejection of
a successful VM prefix, distinct from a VM trap or exhausted fuel. -/
def Violates (c : Contract) : Fault → Outcome → Prop
  | .fuel, result => result = .outOfFuel
  | .trap e, result => result = .trap e
  | .magnitude a, result => c.maxAbs < a ∧ ∃ v tail spare,
      result = .cont (.int v :: tail) spare ∧ v.natAbs = a

def First (c : Contract) (fuel : Nat) (code : List Instr) (s : List Value)
    (n : Nat) (why : Fault) : Prop :=
  n < code.length ∧
  (∀ j ≤ n, ∃ stack spare, exec c.maxStack [] fuel (code.take j) s = .cont stack spare ∧
    inRange c.maxAbs stack = true) ∧
  Violates c why (exec c.maxStack [] fuel (code.take (n + 1)) s)

private theorem first_zero {c : Contract} {fuel : Nat} {i : Instr} {rest : List Instr}
    {s : List Value} {why : Fault} (ok : inRange c.maxAbs s = true)
    (bad : Violates c why (exec c.maxStack [] fuel [i] s)) :
    First c fuel (i :: rest) s 0 why := by
  refine ⟨by simp, ?_, bad⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨_, _, exec_nil .., ok⟩

private theorem first_succ {c : Contract} {fuel : Nat} {i : Instr} {rest : List Instr}
    {s next : List Value} {why : Fault} {n : Nat} (ok : inRange c.maxAbs s = true)
    (stepOk : step c.maxStack [] i s = .ok next) (h : First c fuel rest next n why) :
    First c (fuel + 1) (i :: rest) s (n + 1) why := by
  obtain ⟨bound, earlier, bad⟩ := h
  refine ⟨by simpa using bound, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact ⟨_, _, exec_nil .., ok⟩
    | succ j =>
      rw [List.take_succ_cons, exec, stepOk]
      exact earlier j (by omega)
  · rw [List.take_succ_cons, exec, stepOk]
    exact bad

private theorem loop_first {c : Contract} {fuel base pos : Nat} {code : List Instr}
    {s : DStack} {why : Fault} (wf : s.WF) (ok : inRange c.maxAbs s.vals = true)
    (h : loop c fuel code s base = .error (.instruction pos why)) :
    ∃ n, pos = base + n ∧ First c fuel code s.vals n why := by
  induction code generalizing fuel s base with
  | nil => rw [loop] at h; split at h <;> cases h
  | cons i rest ih =>
    cases fuel with
    | zero =>
      rw [loop] at h
      cases h
      exact ⟨0, rfl, first_zero ok rfl⟩
    | succ f =>
      rw [loop] at h
      split at h <;> try simp only [Except.error.injEq, reduceCtorEq] at h
      rename_i op
      obtain ⟨agree, preserve⟩ := stepD_agree (maxStack := c.maxStack)
        (env := []) (i := i) wf
      cases hd : stepD c.maxStack [] i s with
      | error e =>
        rw [hd] at agree h
        cases h
        refine ⟨0, rfl, first_zero ok ?_⟩
        rw [exec, ← agree]
        rfl
      | ok next =>
        rw [hd] at agree h
        have hs : step c.maxStack [] i s.vals = .ok next.vals := agree.symm
        dsimp only at h
        split at h <;> try simp only [Except.error.injEq, reduceCtorEq] at h
        rename_i v tail eq
        split at h
        · rename_i le
          have range := Meter.top_range ok op hs
          have good : inRange c.maxAbs next.vals = true := by
            rw [← range, eq]
            simp [Meter.topOK, le]
          obtain ⟨n, hn, bad⟩ := ih (preserve next hd) good h
          exact ⟨n + 1, by omega, first_succ ok hs bad⟩
        · rename_i large
          cases h
          refine ⟨0, rfl, first_zero ok ?_⟩
          simp only [exec, hs, exec_nil, Violates]
          exact ⟨by omega, v, tail, f, by rw [eq], rfl⟩

theorem instruction_sound {c : Contract} {fuel pos : Nat} {b : Bytes} {why : Fault}
    (h : diagnose c fuel b = .error (.instruction pos why)) :
    c.allowReplacement = true ∧ c.observeSteps = false ∧ pos < 81 ∧
      ∃ t, Wide.lift b = some t ∧ First c fuel t.lower [] pos why := by
  unfold diagnose at h
  split at h <;> try simp only [Except.error.injEq, reduceCtorEq] at h
  rename_i pol
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at pol
  split at h <;> try simp only [Except.error.injEq, reduceCtorEq] at h
  rename_i t ht
  have lift : Wide.lift b = some t := by rw [← lift_eq, ht]; rfl
  split at h
  · rename_i e he
    cases h
    obtain ⟨n, eq, bad⟩ := loop_first (DStack.ofList_wf []) rfl he
    rw [Nat.zero_add] at eq
    subst pos
    exact ⟨pol.1, pol.2, Nat.lt_of_lt_of_le bad.1 (Meter.lift_cost lift).1, t, lift, bad⟩
  · split at h <;> cases h

private theorem read_step {i : Instr} {p q : List IntSum}
    (hop : IntSum.readOp i p = some q) :
    sumOp i = true ∧ (∃ v tail, pendingValues q = .int v :: tail) ∧
    ∀ m next, step m [] i (pendingValues p) = .ok next → next = pendingValues q := by
  unfold IntSum.readOp at hop
  split at hop <;> cases hop
  · refine ⟨rfl, ⟨_, _, rfl⟩, ?_⟩
    intro m next hs
    rw [step] at hs
    split at hs <;> cases hs
    rfl
  · refine ⟨rfl, ⟨_, _, rfl⟩, ?_⟩
    intro m next hs
    cases hs
    rfl

private theorem typed {e : Refusal} {p : List IntSum} {t : IntSum} {code : List Instr} {s : DStack}
    (c : Contract) (fuel base : Nat) (scan : IntSum.scan code p = some [t])
    (wf : s.WF) (vals : s.vals = pendingValues p) (h : loop c fuel code s base = .error e) :
    ∃ n why, e = .instruction n why := by
  induction code generalizing fuel base s p with
  | nil =>
    rw [IntSum.scan, Option.some.injEq] at scan
    subst p
    simp [loop, vals, pendingValues] at h
  | cons i rest ih =>
    rw [IntSum.scan, Option.bind_eq_some_iff] at scan
    obtain ⟨q, hop, more⟩ := scan
    obtain ⟨op, ⟨v, tail, head⟩, same⟩ := read_step hop
    cases fuel with
    | zero => rw [loop] at h; cases h; exact ⟨_, _, rfl⟩
    | succ f =>
      rw [loop, ite_eq_left op] at h
      cases hd : stepD c.maxStack [] i s with
      | error => rw [hd] at h; cases h; exact ⟨_, _, rfl⟩
      | ok next =>
        obtain ⟨agree, preserve⟩ := stepD_agree (maxStack := c.maxStack)
          (env := []) (i := i) wf
        rw [hd, vals] at agree
        have hv : next.vals = pendingValues q := same _ _ agree.symm
        simp only [hd, hv.trans head] at h
        split at h
        · exact ih _ _ more (preserve next hd) hv h
        · cases h; exact ⟨_, _, rfl⟩

/-- A policy-permitted, lifted input that fails recompilation always has
an instruction witness. Internal shape and result encoding failures are unreachable. -/
theorem refusal_complete {c : Contract} {fuel : Nat} {b : Bytes} {t : IntSum}
    (allow : c.allowReplacement = true) (timing : c.observeSteps = false)
    (lift : Wide.lift b = some t) :
    Wide.recompile c fuel b = none ↔
      ∃ n why, diagnose c fuel b = .error (.instruction n why) := by
  constructor
  · intro failed
    have ht : diagnoseLift b = .ok t := by simp [diagnoseLift, Scan.lift_eq, lift]
    simp only [diagnose, allow, timing, ht, Bool.not_false, Bool.and_self, ↓reduceIte]
    have scan : IntSum.scan t.lower [] = some [t] := by
      have h := lift_lower t
      unfold IntSum.liftCode at h
      split at h <;> cases h
      assumption
    cases hr : diagnoseReplay c fuel t with
    | ok r =>
      obtain ⟨v,k⟩ := r
      have hs : replay c fuel t.lower [] = some (v,k) := by rw [← replay_eq, hr]; rfl
      obtain ⟨_, _, ok⟩ := recompile_complete allow timing lift hs
      rw [ok] at failed
      contradiction
    | error e =>
      obtain ⟨n, why, rfl⟩ := typed c fuel 0 scan (DStack.ofList_wf []) rfl hr
      exact ⟨n, why, rfl⟩
  · rintro ⟨n, why, h⟩
    rw [← diagnose_eq, h]
    rfl

private def zeros : Nat → IntSum
  | 0 => .lit 0
  | n + 1 => .add (zeros n) (.lit 0)

private def tight : Contract := ⟨2,0,true,false⟩

private theorem zeros_loop (n f : Nat) (tail : List Instr) :
    loop tight (2*n + 1 + f) ((zeros n).lower ++ tail) (DStack.ofList []) 0 =
      loop tight f tail (DStack.ofList [.int 0]) (2*n + 1) := by
  induction n generalizing f tail with
  | zero =>
    rw [show 2*0 + 1 + f = f + 1 by omega]
    rfl
  | succ n ih =>
    rw [zeros, IntSum.lower, List.append_assoc, List.append_assoc,
      show 2*(n+1) + 1 + f = 2*n + 1 + (f + 2) by omega, ih]
    rw [show 2*(n+1) + 1 = 2*n + 1 + 2 by omega]
    rfl

/-- Smallest uniform number of instruction positions required to locate
all faults. Forty-one literals and forty adds can exhaust fuel on the last add. -/
theorem positions_iff (k : Nat) :
    (∀ c fuel b n why, diagnose c fuel b = .error (.instruction n why) → n < k) ↔
      81 ≤ k := by
  constructor
  · intro all
    let t := zeros 40
    have emitOk : emit t = some (frame (body t)) := by
      have fit : fits t = true := by unfold t; decide
      have length (n : Nat) : (body (zeros n)).length = 3*n + 2 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [zeros, body, List.length_append, List.length_append, ih]
          change 3*n + 2 + 2 + 1 = _
          omega
      have len : (body t).length ≤ 123 := by unfold t; rw [length]; decide
      simp [emit, fit, len]
    have lifted : diagnoseLift (frame (body t)) = .ok t := by
      simp [diagnoseLift, Scan.lift_eq, Wide.lift, lift_emit emitOk]
    apply all tight 80 (frame (body t)) 80 .fuel
    have permit : (tight.allowReplacement && !tight.observeSteps) = true := rfl
    simp only [diagnose, lifted, permit, ↓reduceIte]
    have fail : diagnoseReplay tight 80 t = .error (.instruction 80 .fuel) := by
      unfold diagnoseReplay t
      rw [zeros, IntSum.lower, List.append_assoc]
      exact (zeros_loop 39 1 [.pushInt 0, .add]).trans rfl
    rw [fail]
  · intro le _ _ _ _ _ h
    exact Nat.lt_of_lt_of_le (instruction_sound h).2.2.1 le

end AxiomProofs.Recompile.Wasm.Wide.Diagnostic
