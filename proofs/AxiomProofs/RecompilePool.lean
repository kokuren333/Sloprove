import AxiomLang.RecompilePool

/-! # Residual elimination and an encoded lower bound for comparison trees -/

open AxiomLang AxiomVM Recompile.Pool

namespace AxiomProofs.Recompile.Pool

theorem in_tree (l : Form) : Tree (source l) := by
  cases l
  · exact .add (.gate .x .y (.lit 0) (.sub .x .y)) .y
  · exact .add (.gate .y .x (.lit 0) (.sub .y .x)) .x
  · exact .gate .x .y .y .x

theorem eval_source (l : Form) (x y : Int) :
    (source l).eval (inputs x y) = pool x y := by
  cases l <;> by_cases h : x < y <;> by_cases g : y < x <;>
    simp [source, residual, inputs, Expr.eval, Var.lookup, h, g, pool] <;>
    first | exact (Int.max_eq_left (by omega)).symm | exact (Int.max_eq_right (by omega)).symm

def costs : Form → Nat × Nat
  | .direct => (6,3)
  | _ => (10,4)

theorem compile_source (l : Form) :
    compile (source l) = some (code l) ∧ budget (source l) = some (costs l) := by
  cases l <;> exact ⟨rfl,rfl⟩

theorem execute (l : Form) (x y : Int) (m k : Nat) (hm : (costs l).2 ≤ m) :
    exec m (values x y) ((costs l).1 + k) (code l) [] =
      .cont [.int (pool x y)] k := by
  obtain ⟨hc,hb⟩ := compile_source l
  obtain ⟨c,hc',he⟩ := budget_correct (source l) (inputs x y)
    (vals := values x y) (val := .int (pool x y)) rfl hb (by rw [eval_source]; rfl)
  rw [hc] at hc'
  cases hc'
  have hs := exec_maxStack_mono _ _ _ _ _ hm (Nat.zero_le _) he
  have he' := exec_fuel_mono _ _ _ _ _ _ _ k hs
  rw [Nat.zero_add] at he'
  exact he'

theorem run_bits (l : Form) (x y : Int) (m k : Nat) (hm : (costs l).2 ≤ m) :
    runEncoded m ((costs l).1 + k) (values x y) (bits l) =
      some (.inl (.ok (.int (pool x y)))) := by
  rw [bits, runEncoded_encodeCode, AxiomVM.run, execute l x y m k hm]

theorem bits_size (l : Form) :
    (bits l).length = match l with
      | .skipY => 50
      | .skipX => 49
      | .direct => 30 := by cases l <;> rfl

/-- At five bits only slot zero fits. Below thirty bits, arithmetic preserves
parity on the two probes. A gate must either compare two copies of slot zero
or have two copies of slot zero as its arms. -/
private def Small (e : Term) (n : Nat) : Prop :=
  5 ≤ n ∧
  (n < 6 → ∀ y, e.eval (inputs 0 y) = (0 : Int)) ∧
  (n < 30 → (e.eval (inputs 0 (-1)) : Int) % 2 = (e.eval (inputs 0 1) : Int) % 2)

private theorem invariant {e : Term} (t : Tree e) :
    ∃ c, compile e = some c ∧ Small e (encodeCode c).length := by
  have app (a b : List Instr) : (encodeCode (a ++ b)).length =
      (encodeCode a).length + (encodeCode b).length := by
    simp [encodeCode, List.flatMap_append]
  induction t with
  | x => exact ⟨[.load 0], rfl, by decide, fun _ _ => rfl, fun _ => rfl⟩
  | y => exact ⟨[.load 1], rfl, by decide, fun h => by contradiction, fun _ => rfl⟩
  | lit n =>
    refine ⟨[.pushInt n], rfl, ?_⟩
    have len : (encodeCode [.pushInt n]).length = n.natAbs + 6 := by
      cases n <;> simp [encodeCode, encodeInstr, encodeInt, encodeNat_length]
    rw [len]
    exact ⟨by omega, fun h => by omega, fun _ => rfl⟩
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib =>
    obtain ⟨ca,ha,ma,_,pa⟩ := ia
    obtain ⟨cb,hb,mb,_,pb⟩ := ib
    simp only [compile,ha,hb]
    refine ⟨_,rfl,?_⟩
    simp only [Small, app]
    refine ⟨by omega, fun h => by omega, fun h => ?_⟩
    specialize pa (by omega)
    specialize pb (by omega)
    simp only [Expr.eval]
    first
    | rw [Int.add_emod, pa, pb, ← Int.add_emod]
    | rw [Int.sub_emod, pa, pb, ← Int.sub_emod]
    | rw [Int.mul_emod, pa, pb, ← Int.mul_emod]
  | gate _ _ _ _ ia ib it ie =>
    obtain ⟨ca,ha,ma,sa,_⟩ := ia
    obtain ⟨cb,hb,mb,sb,_⟩ := ib
    obtain ⟨ct,ht,mt,st,pt⟩ := it
    obtain ⟨ce,he,me,se,pe⟩ := ie
    have lt : (encodeCode [.lt]).length = 4 := rfl
    have sel : (encodeCode [.select]).length = 4 := rfl
    simp only [compile,ha,hb,ht,he]
    refine ⟨_,rfl,?_⟩
    simp only [Small, app, lt, sel]
    refine ⟨by omega, fun h => by omega, fun h => ?_⟩
    by_cases guardSmall : (encodeCode ca).length + (encodeCode cb).length < 11
    · simp [Expr.eval, sa (by omega), sb (by omega), pe (by omega)]
    · simp only [Expr.eval, st (by omega), se (by omega)]
      split <;> split <;> rfl

theorem minimum {e : Term} {c : List Instr} (t : Tree e) (hc : compile e = some c)
    (same : ∀ x y, e.eval (inputs x y) = pool x y) :
    (bits .direct).length ≤ (encodeCode c).length := by
  obtain ⟨d,hd,_,_,p⟩ := invariant t
  rw [hc] at hd
  cases hd
  change 30 ≤ _
  apply Nat.le_of_not_gt
  intro short
  specialize p short
  rw [same,same] at p
  contradiction

variable {bs out : List Bool} {m f g : Nat}

theorem lift_iff {l : Form} :
    lift bs = some l ↔ l ≠ .direct ∧ bs = bits l := by
  constructor
  · intro h
    simp [lift,guard] at h
    split at h
    · rw [Option.bind_some] at h
      obtain ⟨ops,hd,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i eq
        cases h
        rw [eq] at hd
        exact ⟨by decide,(encodeCode_decodeCode hd).symm⟩
      · split at h
        · rename_i eq
          cases h
          rw [eq] at hd
          exact ⟨by decide,(encodeCode_decodeCode hd).symm⟩
        · contradiction
    · contradiction
  · rintro ⟨ne,rfl⟩
    cases l <;> first | contradiction | rfl

theorem recompile_iff :
    recompile m f bs = some (out,g) ↔
      4 ≤ m ∧ 10 ≤ f ∧ out = bits .direct ∧ g = f - 4 ∧
      (bs = bits .skipY ∨ bs = bits .skipX) := by
  constructor
  · intro h
    simp [recompile,guard] at h
    split at h
    · rename_i ok
      rw [Option.bind_some] at h
      obtain ⟨l,hl,ret⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ne,rfl⟩ := lift_iff.mp hl
      cases ret
      exact ⟨ok.1,ok.2,rfl,rfl,by cases l <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl⟩
    · contradiction
  · rintro ⟨hm,hf,rfl,rfl,h|h⟩
    · simp [recompile,guard,hm,hf,lift_iff.mpr (And.intro (by decide) h)]
    · simp [recompile,guard,hm,hf,lift_iff.mpr (And.intro (by decide) h)]

/-- Preserve the exact spare fuel even if a subsequent computation traps. -/
theorem continuation (l : Form) (ne : l ≠ .direct) (x y : Int) (k : Nat)
    (hm : 4 ≤ m) (tail : List Instr) :
    exec m (values x y) (6+k) (code .direct ++ tail) [] =
      exec m (values x y) (10+k) (code l ++ tail) [] := by
  have dst := execute .direct x y m k (by change 3 ≤ m; omega)
  have ref := execute l x y m k (by cases l <;> first | contradiction | exact hm)
  rw [show costs l = (10,4) by cases l <;> first | contradiction | rfl] at ref
  change exec _ _ (10+k) _ _ = _ at ref
  change exec _ _ (6+k) _ _ = _ at dst
  rw [exec_append,exec_append,dst,ref]

theorem recompile_sound (h : recompile m f bs = some (out,g)) (x y : Int) :
    out.length = 30 ∧ out.length + 19 ≤ bs.length ∧ g + 4 = f ∧
    runEncoded m g (values x y) out = runEncoded m f (values x y) bs ∧
    runEncoded m f (values x y) bs = some (.inl (.ok (.int (pool x y)))) := by
  obtain ⟨hm,hf,rfl,rfl,hbs⟩ := recompile_iff.mp h
  have dst := run_bits .direct x y m (f-10) (by change 3 ≤ m; omega)
  rw [show (costs .direct).1 + (f-10) = f-4 by change 6 + _ = _; omega] at dst
  have ref : runEncoded m f (values x y) bs = some (.inl (.ok (.int (pool x y)))) := by
    rw [show f = 10 + (f-10) by omega]
    rcases hbs with rfl|rfl
    · exact run_bits .skipY x y m (f-10) hm
    · exact run_bits .skipX x y m (f-10) hm
  exact ⟨rfl,by rcases hbs with rfl|rfl <;> decide,by omega,dst.trans ref.symm,ref⟩

end AxiomProofs.Recompile.Pool
