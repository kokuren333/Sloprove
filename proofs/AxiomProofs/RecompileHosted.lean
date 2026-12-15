import AxiomLang.RecompileHosted
import AxiomProofs.RecompileNeural

/-! # Hosted admission, observable publication and retry accounting -/

open AxiomVM Recompile.Hosted

namespace AxiomProofs.Recompile.Hosted

def Within (c : Policy) (s : List Value) : Prop :=
  s.length ≤ c.slots ∧ ∀ v ∈ s, match v with
    | .int i => i.natAbs ≤ c.magnitude
    | .bool _ => True
    | .nat _ => False

theorem fits_iff (c : Policy) (s : List Value) : fits c s = true ↔ Within c s := by
  simp only [fits, Within, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  cases v <;> simp

def Peaks (c : Policy) (x : Int) (f : Nat) (ops : List Instr) (s : List Value) : Prop :=
  ∀ n : Nat, ∃ stack k,
    exec c.slots [.int x] f (ops.take n) s = .cont stack k ∧ Within c stack

/-- Actual decoded execution, including instruction boundaries and spare fuel. -/
def Safe (c : Policy) (x : Int) (j : Job) (r : Reply) (steps : Nat) : Prop :=
  ∃ ops, decodeCode j.1 = some ops ∧ ops.length = steps ∧
    exec c.slots [.int x] j.2 ops [] = .cont [.int r.1] r.2 ∧ Peaks c x j.2 ops []

variable {c : Policy} {x : Int} {j p : Job} {r : Reply} {steps : Nat}

theorem probe_sound {f : Nat} {ops : List Instr} {s : List Value}
    (h : probe c x f ops s = some r) :
    exec c.slots [.int x] f ops s = .cont [.int r.1] r.2 ∧ Peaks c x f ops s := by
  induction ops generalizing f s with
  | nil =>
    unfold probe at h
    split at h
    · rename_i fit
      split at h
      · cases h
        exact ⟨exec_nil .., fun _ => ⟨_, f, by simp [exec_nil], (fits_iff ..).mp fit⟩⟩
      · contradiction
    · contradiction
  | cons i ops ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      rw [probe] at h
      split at h
      · rename_i fit
        split at h
        · rename_i next hs
          obtain ⟨done, peak⟩ := ih h
          refine ⟨by rw [exec, hs]; exact done, ?_⟩
          intro n
          cases n with
          | zero => exact ⟨_,_,exec_nil ..,(fits_iff ..).mp fit⟩
          | succ n =>
            obtain ⟨stack,k,run,ok⟩ := peak n
            exact ⟨stack,k,by rw [List.take_succ_cons, exec, hs]; exact run,ok⟩
        · contradiction
      · contradiction

/-- No false refusals in the monitor itself for a safe integer return. -/
theorem probe_complete {f : Nat} {ops : List Instr} {s : List Value}
    (done : exec c.slots [.int x] f ops s = .cont [.int r.1] r.2)
    (peak : Peaks c x f ops s) : probe c x f ops s = some r := by
  induction ops generalizing f s with
  | nil =>
    rw [exec_nil] at done
    cases done
    obtain ⟨_,_,he,ok⟩ := peak 0
    rw [List.take_zero, exec_nil] at he
    cases he
    simp [probe, (fits_iff ..).mpr ok]
  | cons i rest ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      obtain ⟨_,_,he,ok⟩ := peak 0
      rw [List.take_zero, exec_nil] at he
      cases he
      rw [exec] at done
      split at done
      · contradiction
      · rename_i next hs
        rw [probe, ite_eq_left ((fits_iff ..).mpr ok), hs]
        apply ih done
        intro n
        have tail := peak (n+1)
        simp only [List.take_succ_cons, exec, hs] at tail
        exact tail

theorem execution (h : Safe c x j r steps) :
    runEncoded c.slots j.2 [.int x] j.1 = some (.inl (.ok (.int r.1))) ∧
    j.2 = steps + r.2 ∧
    ∀ snap, stage c x j snap = some ⟨r :: snap.journal, snap.spent + steps⟩ := by
  obtain ⟨ops,hd,rfl,he,_⟩ := h
  have fuel := exec_fuel_exact _ _ _ _ _ _ _ he
  refine ⟨by simp [runEncoded, hd, run, he], fuel, ?_⟩
  intro snap
  simp [stage, hd, he, show j.2 - r.2 = ops.length by omega]

private theorem inspect_sound {ops : List Instr}
    (hd : decodeCode j.1 = some ops) (n : ops.length = steps)
    (h : inspect c x j = some r) : Safe c x j r steps := by
  rw [inspect, hd, Option.bind_some] at h
  exact ⟨ops,hd,n,probe_sound h⟩

theorem reference_sound (h : reference c x j = some r) :
    c.canRead = true ∧ c.canPublish = true ∧ 21 ≤ c.allowance ∧
    x.natAbs ≤ c.magnitude ∧ j.1.length ≤ 256 ∧ Safe c x j r 21 ∧
    ∃ t a b, j.1 = Recompile.Neural.bits t (.twin a b) ∧
      r.1 = (Recompile.Neural.source t (.twin a b)).eval (.cons x .nil) := by
  simp [reference, guard] at h
  split at h
  · rename_i allow
    rw [Option.bind_some] at h
    split at h
    · rename_i bound
      rw [Option.bind_some] at h
      obtain ⟨⟨t,a,b⟩,hl,hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨eq,len⟩ := Neural.bits_lift hl
      have hd : decodeCode j.1 = some (Recompile.Neural.code t (.twin a b)) := by
        rw [eq]; exact decodeCode_encodeCode _
      have safe : Safe c x j r 21 := inspect_sound hd rfl hr
      refine ⟨allow.1,allow.2.1,allow.2.2.1,bound,len,safe,t,a,b,eq,?_⟩
      obtain ⟨run,fuel,_⟩ := execution safe
      rw [eq, fuel] at run
      have hs := Neural.run_bits t x (.twin a b) c.slots r.2 allow.2.2.2.1
      rw [Neural.eval_source]
      exact Option.some.inj (run.symm.trans hs) |> Sum.inl.inj |> Except.ok.inj |> Value.int.inj
    · contradiction
  · contradiction

theorem eligible_sound (h : eligible c x j p r = true) :
    c.canReplace = true ∧ c.canRetry = true ∧ c.observeSteps = false ∧
    31 ≤ c.allowance ∧ Safe c x p r 10 ∧ p.1.length + 54 ≤ j.1.length ∧
    ∀ y : Int, runEncoded c.slots p.2 [.int y] p.1 = runEncoded c.slots j.2 [.int y] j.1 := by
  unfold eligible at h
  split at h
  · rename_i auth
    split at h
    · split at h
      · rename_i pass
        obtain ⟨_,_,_,_,t,a,b,_,eq⟩ := Neural.recompile_iff.mp pass
        have hd : decodeCode p.1 = some (Recompile.Neural.code t (.single (a+b))) := by
          rw [eq]; exact decodeCode_encodeCode _
        exact ⟨auth.1,auth.2.1,auth.2.2.1,auth.2.2.2,inspect_sound hd rfl (of_decide_eq_true h),
          (Neural.recompile_sound pass x).1,fun y => (Neural.recompile_sound pass y).2.2.1⟩
      · contradiction
    · contradiction
  · contradiction

theorem refused (h : reference c x j = none) (old : Journal) (veto : Bool) :
    dispatch c x j p old veto = none := by
  simp [dispatch, h]

theorem fallback (h : reference c x j = some r) (bad : eligible c x j p r = false)
    (old : Journal) (veto : Bool) :
    dispatch c x j p old veto = some ⟨r :: old,21⟩ := by
  obtain ⟨_,_,_,_,_,safe,_⟩ := reference_sound h
  simp [dispatch, h, bad, (execution safe).2.2]

theorem rollback (h : reference c x j = some r) (ok : eligible c x j p r = true)
    (old : Journal) :
    dispatch c x j p old false = some ⟨r :: old,10⟩ ∧
    dispatch c x j p old true = some ⟨r :: old,31⟩ ∧
    p.2 - r.2 + (j.2 - r.2) = 31 := by
  obtain ⟨_,_,_,_,_,refSafe,_⟩ := reference_sound h
  obtain ⟨_,_,_,_,optSafe,_⟩ := eligible_sound ok
  obtain ⟨_,hf,base⟩ := execution refSafe
  obtain ⟨_,hg,trial⟩ := execution optSafe
  exact ⟨by simp [dispatch,h,ok,trial], by simp [dispatch,h,ok,trial,base], by omega⟩

/-- Any ceiling covering both outcomes must cover a completed trial
followed by a full rerun. The same bound suffices for either outcome. -/
theorem minimum (h : reference c x j = some r) (ok : eligible c x j p r = true)
    (old : Journal) (limit : Nat) :
    (∀ veto, ∃ n ≤ limit, dispatch c x j p old veto = some ⟨r :: old,n⟩) ↔ 31 ≤ limit := by
  obtain ⟨yes,no,_⟩ := rollback h ok old
  constructor
  · intro both
    obtain ⟨n,bound,eq⟩ := both true
    rw [no] at eq
    cases eq
    exact bound
  · intro bound veto
    cases veto
    · exact ⟨10,by omega,yes⟩
    · exact ⟨31,bound,no⟩

/-- Compare with the reference-only observation, including refusal.
The private step count is observable only on request. -/
theorem dispatch_sound (c : Policy) (x : Int) (j p : Job) (old : Journal) (veto : Bool) :
    (dispatch c x j p old veto).map Receipt.journal =
      (reference c x j).map (fun reply => reply :: old) ∧
    ∀ out, dispatch c x j p old veto = some out →
      out.spent ≤ c.allowance ∧ (c.observeSteps = true → out.spent = 21) := by
  cases h : reference c x j with
  | none => simp [refused h]
  | some r =>
    cases ok : eligible c x j p r with
    | false =>
      rw [fallback h ok]
      simp [(reference_sound h).2.2.1]
    | true =>
      obtain ⟨_,_,hidden,bound,_⟩ := eligible_sound ok
      obtain ⟨yes,no,_⟩ := rollback h ok old
      cases veto
      · rw [yes]
        simp [hidden, show 10 ≤ c.allowance by omega]
      · rw [no]
        simp [hidden,bound]

end AxiomProofs.Recompile.Hosted
