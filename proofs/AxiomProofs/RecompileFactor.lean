import AxiomLang.RecompileFactor

/-! # Bilinear translation validation and minimum template size -/

open AxiomLang AxiomVM Recompile.Factor

namespace AxiomProofs.Recompile.Factor

theorem eval_source (l : Layer) (i : Input) :
    (source l).eval (inputs i) = score (matrix l) i := by
  cases l with
  | dense => rfl
  | shared p =>
    change (i.y*p.a + i.w*p.b) * (i.z*p.k + i.x) =
      (i.y*p.a + i.w*p.b)*i.x + (i.y*(p.k*p.a) + i.w*(p.k*p.b))*i.z
    rw [Int.add_comm (i.z*p.k), Int.mul_add, Int.mul_comm i.z, ← Int.mul_assoc,
      Int.add_mul _ _ p.k, Int.mul_assoc i.y _ p.k, Int.mul_assoc i.w _ p.k, Int.mul_comm p.a p.k,
      Int.mul_comm p.b p.k]

def costs : Layer → Nat × Nat
  | .dense _ => (19,4)
  | .shared _ => (13,3)

theorem compile_source (l : Layer) :
    compile (source l) = some (code l) ∧ budget (source l) = some (costs l) := by
  cases l <;> exact ⟨rfl,rfl⟩

theorem execute (l : Layer) (i : Input) (m k : Nat) (hm : (costs l).2 ≤ m) :
    exec m (values i) ((costs l).1 + k) (code l) [] =
      .cont [.int (score (matrix l) i)] k := by
  obtain ⟨hc,hb⟩ := compile_source l
  obtain ⟨c,hc',he⟩ := budget_correct (source l) (inputs i)
    (vals := values i) (val := .int (score (matrix l) i)) rfl hb
    (by rw [eval_source]; rfl)
  rw [hc] at hc'
  cases hc'
  have hs := exec_maxStack_mono _ _ _ _ _ hm (Nat.zero_le _) he
  have he' := exec_fuel_mono _ _ _ _ _ _ _ k hs
  rw [Nat.zero_add] at he'
  exact he'

theorem run_bits (l : Layer) (i : Input) (m k : Nat) (hm : (costs l).2 ≤ m) :
    runEncoded m ((costs l).1 + k) (values i) (bits l) =
      some (.inl (.ok (.int (score (matrix l) i)))) := by
  rw [bits, runEncoded_encodeCode, AxiomVM.run, execute l i m k hm]

theorem bits_size (l : Layer) :
    (bits l).length = match l with
      | .dense m => 101 + m.a.natAbs + m.b.natAbs + m.c.natAbs + m.d.natAbs
      | .shared p => 68 + p.a.natAbs + p.b.natAbs + p.k.natAbs := by
  have aux (i : Int) : (encodeInstr (.pushInt i)).length = i.natAbs + 6 := by
    cases i <;> simp [encodeInstr, encodeInt, encodeNat_length]
  have load (n : Nat) : (encodeInstr (.load n)).length = 5 + n := by
    simp [encodeInstr, encodeNat_length, Nat.add_comm, Nat.add_left_comm]
  have mul : (encodeInstr .mul).length = 4 := rfl
  have add : (encodeInstr .add).length = 4 := rfl
  cases l <;> simp only [bits, code, row, encodeCode, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil,
    aux, load, mul, add] <;> omega

theorem savings (p : Factors) (nz : p.a ≠ 0 ∨ p.b ≠ 0) :
    (bits (.shared p)).length + 33 ≤ (bits (.dense (expand p))).length := by
  rw [bits_size, bits_size]
  simp only [expand, Int.natAbs_mul]
  have h := Nat.mul_le_mul_left p.k.natAbs
    (show 1 ≤ p.a.natAbs + p.b.natAbs by omega)
  rw [Nat.mul_one, Nat.mul_add] at h
  omega

/-- Each entry is observable at a pair of standard basis vectors. -/
theorem identify {m n : Matrix} (same : ∀ i, score m i = score n i) : m = n := by
  have ha := same ⟨1,0,1,0⟩
  have hb := same ⟨1,0,0,1⟩
  have hc := same ⟨0,1,1,0⟩
  have hd := same ⟨0,1,0,1⟩
  cases m
  cases n
  simp [score] at ha hb hc hd
  simp [ha,hb,hc,hd]

private theorem recover (p : Factors) (nz : p.a ≠ 0 ∨ p.b ≠ 0) :
    propose (code (.dense (expand p))) = some p := by
  change some (Factors.mk p.a p.b
    (if p.a = 0 then p.k*p.b / p.b else p.k*p.a / p.a)) = some p
  split
  · rw [Int.mul_ediv_cancel _ (show p.b ≠ 0 by omega)]
  · rw [Int.mul_ediv_cancel _ (show p.a ≠ 0 by assumption)]

theorem minimum (p : Factors) (nz : p.a ≠ 0 ∨ p.b ≠ 0) (l : Layer)
    (same : ∀ i, (source l).eval (inputs i) = score (expand p) i) :
    (bits (.shared p)).length ≤ (bits l).length := by
  simp only [eval_source] at same
  have e := identify same
  cases l with
  | dense m =>
    change m = expand p at e
    subst m
    have := savings p nz
    omega
  | shared q =>
    change expand q = expand p at e
    have hn : q.a ≠ 0 ∨ q.b ≠ 0 := by
      change (expand q).a ≠ 0 ∨ (expand q).b ≠ 0
      rw [e]
      exact nz
    have eq := recover q hn
    rw [e, recover p nz] at eq
    cases eq
    exact Nat.le_refl _

theorem lift_iff {bs : List Bool} {p : Factors} :
    lift bs = some p ↔ bs.length ≤ 256 ∧ (p.a ≠ 0 ∨ p.b ≠ 0) ∧
      bs = bits (.dense (expand p)) := by
  constructor
  · intro h
    simp [lift, guard] at h
    split at h
    · rw [Option.bind_some] at h
      obtain ⟨ops,hd,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i ok
        cases h
        rw [ok.2] at hd
        exact ⟨by omega, ok.1, (encodeCode_decodeCode hd).symm⟩
      · contradiction
    · contradiction
  · rintro ⟨len,nz,rfl⟩
    have hd : decodeCode (bits (.dense (expand p))) = some (code (.dense (expand p))) :=
      decodeCode_encodeCode _
    simp [lift, guard, hd, recover p nz, nz, Nat.min_eq_right (show (bits (.dense (expand p))).length ≤ 257 by omega), len]

def Peaks (m cap : Nat) (env : List Value) (f : Nat) (ops : List Instr)
    (s : List Value) : Prop :=
  ∀ n : Nat, ∃ stack k, exec m env f (ops.take n) s = .cont stack k ∧
    ∀ v ∈ stack, ∃ z : Int, v = .int z ∧ z.natAbs ≤ cap

private theorem within_iff (cap : Nat) (s : List Value) :
    within cap s = true ↔ ∀ v ∈ s, ∃ z : Int, v = .int z ∧ z.natAbs ≤ cap := by
  rw [within, List.all_eq_true]
  apply forall_congr'
  intro v
  cases v <;> simp

theorem check_iff (m cap : Nat) (env : List Value) (f : Nat) (ops : List Instr)
    (s : List Value) : checkSteps m cap env f ops s = true ↔ Peaks m cap env f ops s := by
  induction ops generalizing s f with
  | nil =>
    simp [checkSteps, within_iff, Peaks, exec_nil]
  | cons op ops ih =>
    cases f with
    | zero =>
      constructor
      · intro h; contradiction
      · intro peak
        obtain ⟨_,_,run,_⟩ := peak 1
        simp [exec] at run
    | succ f =>
      rw [checkSteps, Bool.and_eq_true, within_iff]
      constructor
      · rintro ⟨fit,h⟩ n
        cases n with
        | zero => exact ⟨_,_,exec_nil ..,fit⟩
        | succ n =>
          split at h
          · contradiction
          · rename_i next hs
            obtain ⟨stack,k,run,ok⟩ := (ih f next).mp h n
            exact ⟨stack,k,by rw [List.take_succ_cons, exec, hs]; exact run,ok⟩
      · intro peak
        obtain ⟨_,_,run,ok⟩ := peak 0
        rw [List.take_zero, exec_nil] at run
        cases run
        refine ⟨ok,?_⟩
        split
        · rename_i hs
          obtain ⟨_,_,bad,_⟩ := peak 1
          simp [exec,hs] at bad
        · rename_i next hs
          apply (ih f next).mpr
          intro n
          obtain ⟨stack,k,he,hb⟩ := peak (n+1)
          rw [List.take_succ_cons, exec, hs] at he
          exact ⟨stack,k,he,hb⟩

variable {m f cap g : Nat} {i : Input} {bs out : List Bool}

theorem recompile_iff :
    recompile m f cap i bs = some (out,g) ↔
      4 ≤ m ∧ 19 ≤ f ∧ bs.length ≤ 256 ∧ g = f-6 ∧
      ∃ p : Factors, (p.a ≠ 0 ∨ p.b ≠ 0) ∧ bs = bits (.dense (expand p)) ∧
        out = bits (.shared p) ∧ Peaks m cap (values i) f (code (.dense (expand p))) [] ∧
        Peaks m cap (values i) g (code (.shared p)) [] := by
  constructor
  · intro h
    simp [recompile, guard] at h
    split at h
    · rename_i ok
      rw [Option.bind_some] at h
      obtain ⟨p,hl,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨len,nz,eq⟩ := lift_iff.mp hl
      split at h
      · rename_i ref
        rw [Option.bind_some] at h
        split at h
        · rename_i dst
          cases h
          exact ⟨ok.1,ok.2,len,rfl,p,nz,eq,rfl,(check_iff ..).mp ref,(check_iff ..).mp dst⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨hm,hf,len,rfl,p,nz,eq,rfl,ref,dst⟩
    have hl : lift bs = some p := lift_iff.mpr ⟨len,nz,eq⟩
    simp [recompile, guard, hm, hf, hl, (check_iff ..).mpr ref, (check_iff ..).mpr dst]

/-- Equality holds even at other inputs. Only the original input has a peak certificate. -/
theorem recompile_sound (h : recompile m f cap i bs = some (out,g)) (j : Input) :
    out.length + 33 ≤ bs.length ∧ g + 6 = f ∧
    runEncoded m g (values j) out = runEncoded m f (values j) bs ∧
    ∃ p : Factors, bs = bits (.dense (expand p)) ∧ out = bits (.shared p) ∧
      runEncoded m f (values j) bs = some (.inl (.ok (.int (score (expand p) j)))) ∧
      ∀ l : Layer, (∀ x, (source l).eval (inputs x) = score (expand p) x) →
        out.length ≤ (bits l).length := by
  obtain ⟨hm,hf,_,rfl,p,nz,rfl,rfl,_,_⟩ := recompile_iff.mp h
  have ref := run_bits (.dense (expand p)) j m (f-19) hm
  have dst := run_bits (.shared p) j m (f-19) (by change 3 ≤ m; omega)
  rw [show (costs (.dense (expand p))).1 + (f-19) = f by change 19 + _ = _; omega] at ref
  rw [show (costs (.shared p)).1 + (f-19) = f-6 by change 13 + _ = _; omega] at dst
  exact ⟨savings p nz, by omega, dst.trans ref.symm, p,rfl,rfl,ref,minimum p nz⟩

end AxiomProofs.Recompile.Factor
