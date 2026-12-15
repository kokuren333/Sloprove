import AxiomLang.RecompileAdmission
import AxiomProofs.RecompilePrefix
import AxiomProofs.RecompileSweep

/-! # Optimal closed sums and checked entry-time selection -/

open AxiomVM Recompile

namespace AxiomProofs.Recompile

private theorem recover_step {p : List IntSum} {i : Instr} {m : Nat}
    {env next : List Value} (op : sumOp i = true)
    (ok : step m env i (pendingValues p) = .ok next) :
    ∃ q, IntSum.readOp i p = some q ∧ pendingValues q = next := by
  cases i <;> simp only [sumOp, Bool.false_eq_true] at op
  case pushInt n =>
    rw [step] at ok
    split at ok
    · cases ok
      exact ⟨.lit n :: p, rfl, rfl⟩
    · contradiction
  case add =>
    match p with
    | [] | [_] => simp [step, pendingValues] at ok
    | r :: l :: ps =>
      simp only [pendingValues, List.map_cons, step, Except.ok.injEq] at ok
      exact ⟨.add l r :: ps, rfl, ok⟩

/-- Completeness uses actual VM success, with no parser or depth premise.
Along such an execution the sweep never needs to flush early. -/
private theorem recover_sum {m fuel k : Nat} {env : List Value} {code : List Instr}
    {v : Int} {p : List IntSum} (fits : p.length ≤ m) (ops : code.all sumOp = true)
    (ok : exec m env fuel code (pendingValues p) = .cont [.int v] k) :
    (∃ t : IntSum, IntSum.scan code p = some [t] ∧ t.source.eval .nil = v) ∧
    sweep m p.length fuel code p = ([.pushInt v], k + 1) := by
  induction code generalizing fuel p with
  | nil =>
    rw [exec_nil] at ok
    match p with
    | [] | _ :: _ :: _ => simp [pendingValues] at ok
    | [t] =>
      simp [pendingValues] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨⟨t, rfl, rfl⟩, by simp [sweep, flushSums, emitSums]⟩
  | cons i rest ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at ops
      rw [exec] at ok
      cases hs : step m env i (pendingValues p) with
      | error => simp [hs] at ok
      | ok next =>
        simp only [hs] at ok
        obtain ⟨q, hop, rfl⟩ := recover_step ops.1 hs
        have height := step_height hs
        have bound := step_stack_bound (by simpa [pendingValues] using fits) hs
        simp only [pendingValues, List.length_map] at height bound
        obtain ⟨⟨t, ht, hv⟩, hout⟩ := ih bound ops.2 ok
        refine ⟨⟨t, ?_, hv⟩, ?_⟩
        · simp [IntSum.scan, hop, ht]
        · simp [sweep, ← height, bound, hop, hout]

/-- Competitors are defined by the opcode alphabet and actual serialized
execution. They need not come from our compiler or pass a proposed lift. -/
def Computes (bits : List Bool) (v : Int) : Prop :=
  ∃ code m fuel env, decodeCode bits = some code ∧ code.all sumOp = true ∧
    runEncoded m fuel env bits = some (.inl (.ok (.int v)))

/-- Executable success itself supplies the missing typing premise for
lifting. Recompilation recovers the entire serialized artifact. -/
theorem lift_success {bits : List Bool} {v : Int} (h : Computes bits v) :
    ∃ t : IntSum, (decodeCode bits).bind IntSum.liftCode = some t ∧
      encodeCode t.lower = bits ∧ t.source.eval .nil = v := by
  obtain ⟨code, m, fuel, env, hd, ops, ok⟩ := h
  rw [← encodeCode_decodeCode hd, runEncoded_encodeCode, Option.some.injEq, run] at ok
  split at ok <;> cases ok
  rename_i val k he
  obtain ⟨t, ht, hv⟩ := (recover_sum (p := []) (by simp) ops he).1
  have lift : IntSum.liftCode code = some t := by simp [IntSum.liftCode, ht]
  exact ⟨t, by rw [hd, Option.bind_some, lift],
    by rw [lower_lift lift, encodeCode_decodeCode hd], hv⟩

theorem literal_bits (v : Int) (k : Nat) :
    (literal v k).1.length = v.natAbs + 6 := by
  cases v <;> simp [literal, encodeCode, encodeInstr, encodeInt, encodeNat_length]

/-- Every different spelling needs at least one addition, hence ten
extra bits even without cancellation. -/
theorem sum_bits_gap {bits : List Bool} {v : Int} (h : Computes bits v) :
    bits = (literal v 0).1 ∨ v.natAbs + 16 ≤ bits.length := by
  obtain ⟨t, _, rfl, rfl⟩ := lift_success h
  cases t with
  | lit => exact .inl rfl
  | add l r =>
    have hb := lower_bits (.add l r)
    rw [IntSum.adds] at hb
    right
    omega

theorem literal_optimal (v : Int) (k : Nat) :
    Computes (literal v k).1 v ∧
    ∀ bits, Computes bits v → (literal v k).1.length ≤ bits.length := by
  constructor
  · refine ⟨[.pushInt v], 1, k + 1, [], decodeCode_encodeCode _, rfl, ?_⟩
    simp [literal, runEncoded_encodeCode, run, exec, step]
  · intro bits h
    rcases sum_bits_gap h with rfl | hgap
    · exact Nat.le_refl _
    · rw [literal_bits]
      omega

theorem optimizeAll_minimum {bits : List Bool} {m fuel k : Nat} {env : List Value}
    {code : List Instr} {v : Int} (hd : decodeCode bits = some code)
    (ops : code.all sumOp = true) (ok : exec m env fuel code [] = .cont [.int v] k) :
    optimizeAll m fuel bits = some (literal v k) := by
  have h := (recover_sum (p := []) (by simp) ops ok).2
  simp only [List.length_nil] at h
  simp [optimizeAll, hd, h, literal]

/-- All instruction boundaries, including entry and completion. -/
def WithinLimit (c : Contract) (env : List Value) (fuel : Nat)
    (code : List Instr) (s : List Value) : Prop :=
  ∀ n : Nat, ∃ stack spare,
    exec c.maxStack env fuel (code.take n) s = .cont stack spare ∧
    inRange c.maxAbs stack = true

private theorem closed_step {i : Instr} (op : sumOp i = true)
    (m : Nat) (env s : List Value) : step m env i s = step m [] i s := by
  cases i <;> try contradiction
  case pushInt => rfl
  unfold step
  split <;> first | rfl | contradiction

theorem replay_sound {c : Contract} {fuel k : Nat} {code : List Instr}
    {s : List Value} {v : Int} (env : List Value)
    (h : replay c fuel code s = some (v, k)) :
    code.all sumOp = true ∧
    exec c.maxStack env fuel code s = .cont [.int v] k ∧
    v.natAbs ≤ c.maxAbs ∧ WithinLimit c env fuel code s := by
  induction code generalizing fuel s with
  | nil =>
    unfold replay at h
    split at h
    · split at h
      · rename_i bound
        cases h
        exact ⟨rfl, exec_nil .., bound, fun n =>
          ⟨[.int v], k, by simp [exec_nil], by simp [inRange, bound]⟩⟩
      · contradiction
    · contradiction
    · contradiction
  | cons i rest ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      rw [replay] at h
      split at h
      · rename_i guard
        obtain ⟨op, range⟩ := Bool.and_eq_true_iff.mp guard
        split at h
        · rename_i next hs
          have he := (closed_step op c.maxStack env s).trans hs
          obtain ⟨ops, ok, bound, safe⟩ := ih h
          refine ⟨by simp [op, ops], by rw [exec, he]; exact ok, bound, ?_⟩
          intro n
          cases n with
          | zero => exact ⟨s, _, exec_nil .., range⟩
          | succ n =>
            obtain ⟨stack, spare, hex, hr⟩ := safe n
            exact ⟨stack, spare, by rw [List.take_succ_cons, exec, he]; exact hex, hr⟩
        · contradiction
      · contradiction

theorem checkedSum_sound {c : Contract} {ref : Invocation} {v : Int} {k : Nat}
    (env : List Value) (h : checkedSum c ref = some (v, k)) :
    runEncoded c.maxStack ref.2 env ref.1 = some (.inl (.ok (.int v))) ∧
    optimizeAll c.maxStack ref.2 ref.1 = some (literal v k) ∧
    checkedSum c (literal v k) = some (v, k) ∧ k + 1 ≤ ref.2 := by
  obtain ⟨code, hd, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ops, ok, bound, _⟩ := replay_sound env hr
  have hm : 0 < c.maxStack := exec_stack_bound _ _ _ _ _ _ _ (by simp) ok
  have hf := exec_fuel_exact _ _ _ _ _ _ _ ok
  refine ⟨by simp [runEncoded, hd, run, ok], optimizeAll_minimum hd ops ok, ?_, ?_⟩
  · simp [checkedSum, literal, decodeCode_encodeCode, replay, sumOp, inRange, step, hm, bound]
  · cases code with
    | nil => rw [exec_nil] at ok; cases ok
    | cons => rw [List.length_cons] at hf; omega

/-- No assumption on the proposer. Only a strictly smaller, replayable
minimum with the same residual fuel can displace the reference. -/
theorem chooseSum_spec (c : Contract) (ref proposal : Invocation) :
    chooseSum c ref proposal = ref ∨
    (chooseSum c ref proposal = proposal ∧ c.allowReplacement = true ∧
      c.observeSteps = false ∧ proposal.1.length < ref.1.length ∧
      proposal.2 ≤ ref.2 ∧ ∃ v k, checkedSum c ref = some (v, k) ∧
        checkedSum c proposal = some (v, k) ∧ proposal = literal v k) := by
  unfold chooseSum
  split
  · rename_i guard
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at guard
    split
    · rename_i v k hr
      split
      · rename_i eq
        obtain ⟨_, _, hp, hf⟩ := checkedSum_sound [] hr
        subst proposal
        exact .inr ⟨rfl, guard.1.1, guard.1.2, guard.2, hf, v, k, hr, hp, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

theorem chooseSum_preserves (c : Contract) (ref proposal : Invocation) (env : List Value) :
    let chosen := chooseSum c ref proposal
    checkedSum c chosen = checkedSum c ref ∧
    runEncoded c.maxStack chosen.2 env chosen.1 = runEncoded c.maxStack ref.2 env ref.1 := by
  dsimp only
  rcases chooseSum_spec c ref proposal with same | ⟨eq, _, _, _, _, v, k, hr, hp, _⟩
  · rw [same]
    exact ⟨rfl, rfl⟩
  · rw [eq, hp, hr, (checkedSum_sound env hp).1, (checkedSum_sound env hr).1]
    exact ⟨rfl, rfl⟩

/-- Feeding the automatic pass into admission reaches the minimum on
every successful, permitted replay, including already minimal inputs. -/
theorem chooseSum_optimizeAll {c : Contract} {ref : Invocation} {v : Int} {k : Nat}
    (allow : c.allowReplacement = true) (timing : c.observeSteps = false)
    (h : checkedSum c ref = some (v, k)) :
    (optimizeAll c.maxStack ref.2 ref.1).map (chooseSum c ref) = some (literal v k) := by
  have opt := (checkedSum_sound [] h).2.1
  rw [opt, Option.map_some]
  by_cases shorter : (literal v k).1.length < ref.1.length
  · simp [chooseSum, allow, timing, shorter, h]
  · obtain ⟨_, _, n, _, _, _, fuel, size, same⟩ := optimizeAll_savings opt
    simp only [literal] at shorter
    have hn : n = 0 := by omega
    have eq : literal v k = ref := Prod.ext (same.mp hn) (by unfold literal; omega)
    simp [chooseSum, eq]

end AxiomProofs.Recompile
