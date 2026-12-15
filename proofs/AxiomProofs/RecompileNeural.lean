import AxiomLang.RecompileNeural

/-! # Rational readout, certified VM lifting and a size bound -/

open AxiomLang AxiomVM Recompile.Neural

namespace AxiomProofs.Recompile.Neural

theorem merge_score (a b : Int) (d : Nat) (h : Rat) :
    score (.twin a b) d h = score (.single (a+b)) d h := by
  simp only [score, scale, Rat.div_def, Rat.intCast_add, Rat.add_mul, Rat.mul_add]

def weight : Layer → Int
  | .single w => w
  | .twin a b => a + b

theorem eval_source (t x : Int) (l : Layer) :
    (source t l).eval (.cons x .nil) = relu t x * weight l := by
  cases l <;> by_cases h : x < t <;>
    simp [source, neuron, Expr.eval, Var.lookup, relu, weight, h, Int.mul_add]

theorem readout (t x : Int) (l : Layer) (d : Nat) :
    scale d (relu t x * weight l) = score l d (relu t x : Rat) := by
  cases l
  · simp only [score, weight, scale, Rat.div_def, Rat.intCast_mul, Rat.mul_assoc]
  · rw [merge_score]
    simp only [score, weight, scale, Rat.div_def, Rat.intCast_mul, Rat.mul_assoc]

def costs : Layer → Nat × Nat
  | .single _ => (10,4)
  | .twin .. => (21,5)

theorem compile_source (t : Int) (l : Layer) :
    compile (source t l) = some (code t l) ∧ budget (source t l) = some (costs l) := by
  cases l <;> exact ⟨rfl,rfl⟩

theorem exec_code (t x : Int) (l : Layer) (m k : Nat) (hm : (costs l).2 ≤ m) :
    exec m [.int x] ((costs l).1 + k) (code t l) [] =
      .cont [.int (relu t x * weight l)] k := by
  obtain ⟨hc,hb⟩ := compile_source t l
  obtain ⟨c,hc',he⟩ := budget_correct (source t l) (.cons x .nil)
    (vals := [.int x]) (val := .int (relu t x * weight l)) rfl hb
    (by rw [eval_source]; rfl)
  rw [hc] at hc'
  cases hc'
  have hs := exec_maxStack_mono _ _ _ _ _ hm (Nat.zero_le _) he
  have he' := exec_fuel_mono _ _ _ _ _ _ _ k hs
  rw [Nat.zero_add] at he'
  exact he'

theorem run_bits (t x : Int) (l : Layer) (m k : Nat) (hm : (costs l).2 ≤ m) :
    runEncoded m ((costs l).1 + k) [.int x] (bits t l) =
      some (.inl (.ok (.int (relu t x * weight l)))) := by
  rw [bits, runEncoded_encodeCode, AxiomVM.run, exec_code t x l m k hm]

private theorem block_size (t w : Int) :
    (encodeCode (block t w)).length = 50 + 2 * t.natAbs + w.natAbs := by
  have aux (i : Int) : (encodeInstr (.pushInt i)).length = i.natAbs + 6 := by
    cases i <;> simp [encodeInstr, encodeInt, encodeNat_length]
  simp only [block, encodeCode, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil, aux]
  change 5 + (_ + (4 + (6 + (5 + (_ + (4 + (4 + (_ + (4 + 0))))))))) = _
  omega

theorem bits_size (t : Int) (l : Layer) :
    (bits t l).length = match l with
      | .single w => 50 + 2 * t.natAbs + w.natAbs
      | .twin a b => 104 + 4 * t.natAbs + a.natAbs + b.natAbs := by
  cases l with
  | single w => exact block_size t w
  | twin a b =>
    have app (p q : List Instr) : encodeCode (p ++ q) = encodeCode p ++ encodeCode q :=
      List.flatMap_append
    simp only [bits, code, app, List.length_append, block_size]
    change _ + 4 = _
    omega

theorem savings (t a b : Int) :
    (bits t (.single (a+b))).length + 54 + 2 * t.natAbs ≤
      (bits t (.twin a b)).length := by
  rw [bits_size, bits_size]
  simp only
  omega

/-- Competitors have the same threshold and may choose any integer
numerators. The sample immediately above threshold exposes their sum. -/
theorem minimum (t w : Int) (l : Layer)
    (same : ∀ x : Int, (source t l).eval (.cons x .nil) =
      (source t (.single w)).eval (.cons x .nil)) :
    (bits t (.single w)).length ≤ (bits t l).length := by
  have e := same (t+1)
  have h : relu t (t+1) = 1 := by unfold relu; split <;> omega
  rw [eval_source, eval_source, h, Int.one_mul, Int.one_mul] at e
  change weight l = w at e
  subst w
  cases l with
  | single _ => exact Nat.le_refl _
  | twin a b => exact Nat.le_trans (by simp only [weight]; omega) (savings t a b)

theorem lift_bits (t a b : Int) (bound : (bits t (.twin a b)).length ≤ 256) :
    lift (bits t (.twin a b)) = some (t,a,b) := by
  have dec : decodeCode (bits t (.twin a b)) = some (code t (.twin a b)) :=
    decodeCode_encodeCode _
  have hs : suggest (code t (.twin a b)) = some (t,a,b) := rfl
  simp [lift, guard, Nat.min_eq_right (show (bits t (.twin a b)).length ≤ 257 by omega),
    bound, dec, hs]

theorem bits_lift {bs : List Bool} {t a b : Int} (h : lift bs = some (t,a,b)) :
    bs = bits t (.twin a b) ∧ bs.length ≤ 256 := by
  simp [lift, guard] at h
  split at h
  · rename_i bound
    rw [Option.bind_some] at h
    obtain ⟨ops, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_,_⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      subst ops
      exact ⟨(encodeCode_decodeCode hd).symm, by omega⟩
    · contradiction
  · contradiction

theorem recompile_iff {m f g : Nat} {bs out : List Bool} :
    recompile m f bs = some (out,g) ↔
      5 ≤ m ∧ 21 ≤ f ∧ bs.length ≤ 256 ∧ g = f - 11 ∧
      ∃ t a b, bs = bits t (.twin a b) ∧ out = bits t (.single (a+b)) := by
  constructor
  · intro h
    simp [recompile, guard] at h
    split at h
    · rename_i ok
      rw [Option.bind_some] at h
      obtain ⟨⟨t,a,b⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨ok.1, ok.2, (bits_lift hl).2, rfl, t,a,b,(bits_lift hl).1,rfl⟩
    · contradiction
  · rintro ⟨hm,hf,len,rfl,t,a,b,rfl,rfl⟩
    simp [recompile, guard, hm, hf, lift_bits t a b len]

theorem recompile_sound {m f g : Nat} {bs out : List Bool}
    (h : recompile m f bs = some (out,g)) (x : Int) :
    out.length + 54 ≤ bs.length ∧ g + 11 = f ∧
      runEncoded m g [.int x] out = runEncoded m f [.int x] bs ∧
      ∃ t a b v : Int, bs = bits t (.twin a b) ∧
        runEncoded m f [.int x] bs = some (.inl (.ok (.int v))) ∧
        ∀ d : Nat, scale d v = score (.twin a b) d (relu t x : Rat) := by
  obtain ⟨hm,hf,_,rfl,t,a,b,rfl,rfl⟩ := recompile_iff.mp h
  have ref := run_bits t x (.twin a b) m (f - 21) hm
  have dst := run_bits t x (.single (a+b)) m (f - 21) (by change 4 ≤ m; omega)
  rw [show (costs (.twin a b)).1 + (f - 21) = f by change 21 + _ = _; omega] at ref
  rw [show (costs (.single (a+b))).1 + (f - 21) = f - 11 by change 10 + _ = _; omega] at dst
  have := savings t a b
  exact ⟨by omega, by omega, dst.trans ref.symm, t,a,b,_,rfl,ref,
    readout t x _⟩

end AxiomProofs.Recompile.Neural
