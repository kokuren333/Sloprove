import AxiomLang.RecompilePoolHosted
import AxiomProofs.RecompilePool
import AxiomProofs.RecompileHosted

/-! # Exact prefix ceilings and rollback for a hosted integer maximum -/

open AxiomVM Recompile.Pool Recompile.PoolHosted
open Recompile.Hosted (Policy Job Journal Receipt fits)

namespace AxiomProofs.Recompile.PoolHosted

/-- Every actual instruction boundary, including entry and final result. -/
def Prefixes (c : Policy) (env : List Value) (f : Nat) (ops : List Instr)
    (s : List Value) : Prop :=
  ∀ n : Nat, ∃ stack k, exec c.slots env f (ops.take n) s = .cont stack k ∧
    Hosted.Within c stack

variable {c : Policy} {x y : Int} {j p q : Job}

private theorem nil (env : List Value) (f : Nat) (s : List Value) :
    Prefixes c env f [] s ↔ fits c s = true := by
  simp [Prefixes,exec_nil,Hosted.fits_iff]

private def Advance (c : Policy) (env : List Value) (f : Nat) (ops : List Instr)
    (r : Except Trap (List Value)) : Prop :=
  ∃ t, r = .ok t ∧ Prefixes c env f ops t

private theorem advance_ok (env : List Value) (f : Nat) (ops : List Instr) (s : List Value) :
    Advance c env f ops (.ok s) ↔ Prefixes c env f ops s := by simp [Advance]

private theorem cons (env : List Value) (f : Nat) (i : Instr) (ops : List Instr)
    (s : List Value) :
    Prefixes c env (Nat.succ f) (i :: ops) s ↔ fits c s = true ∧
      Advance c env f ops (step c.slots env i s) := by
  unfold Advance
  rw [Hosted.fits_iff]
  constructor
  · intro h
    obtain ⟨_,_,he,hs⟩ := h 0
    rw [List.take_zero,exec_nil] at he
    cases he
    refine ⟨hs,?_⟩
    cases e : step c.slots env i s with
    | error _ =>
      obtain ⟨_,_,bad,_⟩ := h 1
      simp [exec,e] at bad
    | ok t =>
      refine ⟨t,rfl,fun n => ?_⟩
      simpa only [List.take_succ_cons,exec,e] using h (n+1)
  · rintro ⟨hs,t,e,h⟩ (_|n)
    · exact ⟨_,_,exec_nil ..,hs⟩
    · simpa only [List.take_succ_cons,exec,e] using h n

private theorem push_ok (env : List Value) (f : Nat) (ops : List Instr)
    (b : Prop) [Decidable b] (s : List Value) :
    Advance c env f ops (if b then .ok s else .error .stackOverflow) ↔
    b ∧ Prefixes c env f ops s := by by_cases h : b <;> simp [h,Advance]

private theorem residual_bound (env : List Value) (i j k : Nat) (a b : Int)
    (hi : env[i]? = some (.int a)) (hj : env[j]? = some (.int b)) :
    Prefixes c env (k+10) (block i j) [] ↔
      4 ≤ c.slots ∧ max (max a.natAbs b.natAbs) (a-b).natAbs ≤ c.magnitude := by
  by_cases h : a < b <;>
    simp [block, -Nat.succ_eq_add_one, Nat.add_succ, cons, nil, step, hi, hj,
      push_ok, advance_ok, fits, h, Nat.max_le] <;> omega

private theorem direct_bound (x y : Int) (k : Nat) :
    Prefixes c (values x y) (k+6) (code .direct) [] ↔
      3 ≤ c.slots ∧ max x.natAbs y.natAbs ≤ c.magnitude := by
  by_cases h : x < y <;>
    simp [code, values, -Nat.succ_eq_add_one, Nat.add_succ, cons, nil, step,
      push_ok, advance_ok, fits, h, Nat.max_le] <;> omega

private theorem enough {env : List Value} {f : Nat} {ops : List Instr}
    (h : Prefixes c env f ops []) : ops.length ≤ f := by
  obtain ⟨_,_,he,_⟩ := h ops.length
  rw [List.take_length] at he
  have := exec_fuel_exact _ _ _ _ _ _ _ he
  omega

/-- The formula characterizes every successful bounded prefix, even for
insufficient stack, insufficient fuel and a discarded difference. -/
theorem probe_iff (c : Policy) (x y : Int) (l : Form) (f : Nat) :
    probe c x y l f = true ↔ Prefixes c (values x y) f (code l) [] := by
  by_cases h : (code l).length ≤ f
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    cases l with
    | skipY =>
      rw [show code .skipY = block 0 1 by rfl, show (block 0 1).length = 10 by rfl,
        residual_bound _ _ _ _ x y rfl rfl]
      simp [probe,peak]
    | skipX =>
      rw [show code .skipX = block 1 0 by rfl, show (block 1 0).length = 10 by rfl,
        residual_bound _ _ _ _ y x rfl rfl, Nat.max_comm y.natAbs x.natAbs,
        show (y-x).natAbs = (x-y).natAbs by omega]
      simp [probe,peak]
    | direct =>
      rw [show (code .direct).length = 6 by rfl, direct_bound]
      simp [probe,peak]
  · constructor
    · cases l <;> simp [probe,code,block] at h ⊢ <;> omega
    · exact fun hp => False.elim (h (enough hp))

/-- Require success of the actual decoder, VM and all prefix checks. -/
def Safe (c : Policy) (x y : Int) (j : Job) (k steps : Nat) : Prop :=
  ∃ ops, decodeCode j.1 = some ops ∧ ops.length = steps ∧
    Prefixes c (values x y) j.2 ops [] ∧
    exec c.slots (values x y) j.2 ops [] = .cont [.int (pool x y)] k

private theorem safe_form (l : Form) (f : Nat) (h : probe c x y l f = true) :
    Safe c x y (bits l,f) (f - (Pool.costs l).1) (Pool.costs l).1 := by
  refine ⟨code l,decodeCode_encodeCode _,by cases l <;> rfl,(probe_iff ..).mp h,?_⟩
  have bounds : (Pool.costs l).2 ≤ c.slots ∧ (Pool.costs l).1 ≤ f := by
    cases l <;> simp [probe,Pool.costs] at h ⊢ <;> exact ⟨h.1,h.2.1⟩
  have he := Pool.execute l x y c.slots (f - (Pool.costs l).1) bounds.1
  rw [Nat.add_sub_of_le bounds.2] at he
  exact he

theorem reference_iff :
    reference c x y j = some q ↔
    c.canRead = true ∧ c.canPublish = true ∧ 10 ≤ c.allowance ∧
    probe c x y .skipY j.2 = true ∧ recompile c.slots j.2 j.1 = some q := by
  simp only [reference,Bool.and_eq_true,decide_eq_true_eq, and_assoc]
  split
  · rename_i h
    simp [h.1,h.2.1,h.2.2]
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨e.1,e.2.1,e.2.2.1⟩)

theorem reference_safe (h : reference c x y j = some q) :
    Safe c x y j (j.2-10) 10 ∧ Safe c x y q (j.2-10) 6 := by
  obtain ⟨_,_,_,ok,cert⟩ := reference_iff.mp h
  obtain ⟨_,_,out,g,src⟩ := Pool.recompile_iff.mp cert
  constructor
  · rw [← Prod.eta j]
    rcases src with a|a
    · rw [a]
      exact safe_form .skipY _ ok
    · rw [a]
      exact safe_form .skipX _ ok
  · have direct : probe c x y .direct (j.2-4) = true := by
      simp [probe,peak,Nat.max_le] at ok ⊢
      omega
    rw [← Prod.eta q, out,g,show j.2-10 = j.2-4-6 by omega]
    exact safe_form .direct _ direct

theorem eligible_iff :
    eligible c x y j p = true ↔ reference c x y j = some p ∧
      c.canReplace = true ∧ c.canRetry = true ∧ c.observeSteps = false ∧
      16 ≤ c.allowance := by
  cases h : reference c x y j with
  | none => simp [eligible,h]
  | some expected =>
    have len : (expected.1.take 31).length ≤ 30 := by
      obtain ⟨_,_,_,_,cert⟩ := reference_iff.mp h
      have size := (Pool.recompile_sound cert x y).1
      simp [size]
    by_cases hp : p = expected
    · subst p
      simp [eligible,h,accept,-List.length_take,len,and_assoc]
    · simp [eligible,h,accept,hp,Ne.symm hp]

/-- Input-specific resource certificates and input-independent VM equality. -/
theorem eligible_sound (ok : eligible c x y j p = true) :
    Safe c x y j (j.2-10) 10 ∧ Safe c x y p (j.2-10) 6 ∧
    ∀ a b, runEncoded c.slots p.2 (values a b) p.1 =
      runEncoded c.slots j.2 (values a b) j.1 := by
  have h := (eligible_iff.mp ok).1
  obtain ⟨ref,trial⟩ := reference_safe h
  obtain ⟨_,_,_,_,cert⟩ := reference_iff.mp h
  exact ⟨ref,trial,fun a b => (Pool.recompile_sound cert a b).2.2.2.1⟩

theorem stage_exact {k steps : Nat} (h : Safe c x y j k steps) (snap : Receipt) :
    stage c x y j snap =
      some ⟨(pool x y,k) :: snap.journal,snap.spent + steps⟩ := by
  obtain ⟨ops,hd,rfl,_,he⟩ := h
  have := exec_fuel_exact _ _ _ _ _ _ _ he
  simp [stage,hd,he,show j.2 - k = ops.length by omega]

/-- One result from the original snapshot, even when a completed trial
is discarded. Refusal produces no receipt. -/
theorem dispatch_eq (c : Policy) (x y : Int) (j p : Job) (old : Journal) (veto : Bool) :
    dispatch c x y j p old veto =
      (reference c x y j).map fun _ =>
        ⟨(pool x y,j.2-10) :: old,
          if eligible c x y j p then (if veto then 16 else 6) else 10⟩ := by
  cases h : reference c x y j with
  | none => simp [dispatch,h]
  | some q =>
    obtain ⟨base,trial⟩ := reference_safe h
    cases ok : accept c p q with
    | false => simp [dispatch,h,eligible,ok,stage_exact base]
    | true =>
      have hp : p = q := by
        have ht := ok
        simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ht
        exact ht.2
      subst p
      cases veto <;> simp [dispatch,h,eligible,ok,stage_exact base,stage_exact trial]

theorem dispatch_sound (c : Policy) (x y : Int) (j p : Job) (old : Journal) (veto : Bool) :
    let result := dispatch c x y j p old veto
    (result.map Receipt.journal).getD old =
      (if (reference c x y j).isSome then (pool x y,j.2-10) :: old else old) ∧
    ∀ r, result = some r → r.spent ≤ c.allowance ∧ (c.observeSteps = true → r.spent = 10) := by
  rw [dispatch_eq]
  cases h : reference c x y j with
  | none => simp
  | some q =>
    obtain ⟨_,_,bound,_⟩ := reference_iff.mp h
    cases ok : eligible c x y j p with
    | false => simp [bound]
    | true =>
      obtain ⟨_,_,_,hidden,reserve⟩ := eligible_iff.mp ok
      cases veto <;> simp [hidden,reserve,show 6 ≤ c.allowance by omega]

/-- Least execution reserve covering both outcomes of this retry protocol. -/
theorem minimum (ok : eligible c x y j p = true) (old : Journal) (limit : Nat) :
    (∀ veto, ∃ n ≤ limit, dispatch c x y j p old veto =
      some ⟨(pool x y,j.2-10) :: old,n⟩) ↔ 16 ≤ limit := by
  have ref := (eligible_iff.mp ok).1
  constructor
  · intro both
    obtain ⟨n,hn,eq⟩ := both true
    simp [dispatch_eq,ref,ok] at eq
    omega
  · intro bound veto
    cases veto
    · exact ⟨6,by omega,by simp [dispatch_eq,ref,ok]⟩
    · exact ⟨16,bound,by simp [dispatch_eq,ref,ok]⟩

end AxiomProofs.Recompile.PoolHosted
