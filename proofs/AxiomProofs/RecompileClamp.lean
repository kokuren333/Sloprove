import AxiomLang.RecompileClamp
import AxiomProofs.RecompilePareto

/-! # Exact operand ceilings and size minimization for signed clamps -/

open AxiomLang AxiomVM Recompile Recompile.Clamp
open Recompile.Wasm (Bytes digit sign7)

namespace AxiomProofs.Recompile.Clamp

theorem value_eq (p : Clamp) (x : Int) :
    p.value x = min p.hi (max p.lo x) := by
  have := p.valid
  by_cases l : x < p.lo <;> by_cases h : x < p.hi <;>
    simp [value, source, Expr.eval, Var.lookup, l, h] <;> omega

theorem compile_source (p : Clamp) :
    compile p.source = some p.code ∧ budget p.source = some (11,5) :=
  ⟨rfl,rfl⟩

theorem execute_vm (p : Clamp) (x : Int) (m k : Nat) (hm : 5 ≤ m) :
    exec m [.int x] (11 + k) p.code [] = .cont [.int (p.value x)] k := by
  obtain ⟨hc,hb⟩ := compile_source p
  obtain ⟨c,eq,he⟩ := budget_correct p.source (.cons x .nil)
    (vals := [.int x]) (val := .int (p.value x)) rfl hb rfl
  rw [hc] at eq
  cases eq
  have hs := exec_maxStack_mono _ _ _ _ _ hm (Nat.zero_le _) he
  have hk := exec_fuel_mono _ _ _ _ _ _ _ k hs
  rw [Nat.zero_add] at hk
  exact hk

theorem run_bits (p : Clamp) (x : Int) (m k : Nat) (hm : 5 ≤ m) :
    runEncoded m (11 + k) [.int x] p.bits = some (.inl (.ok (.int (p.value x)))) := by
  rw [bits, runEncoded_encodeCode, AxiomVM.run, execute_vm p x m k hm]

theorem bits_size (p : Clamp) :
    p.bits.length = 55 + 2*p.lo.natAbs + 2*p.hi.natAbs := by
  have aux (i : Int) : (encodeInstr (.pushInt i)).length = i.natAbs + 6 := by
    cases i <;> simp [encodeInstr, encodeInt, encodeNat_length]
  have load : (encodeInstr (.load 0)).length = 5 := rfl
  have lt : (encodeInstr .lt).length = 4 := rfl
  have sel : (encodeInstr .select).length = 4 := rfl
  simp only [bits, code, encodeCode, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil, aux, load, lt, sel]
  omega

private theorem make_self (p : Clamp) : make p.lo p.hi = some p := by
  simp [make, p.valid]

theorem fromBits_iff {bs : List Bool} {p : Clamp} :
    fromBits bs = some p ↔ bs = p.bits := by
  constructor
  · intro h
    simp [fromBits, guard] at h
    split at h
    · rw [Option.bind_some] at h
      obtain ⟨ops,hd,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        subst ops
        exact (encodeCode_decodeCode hd).symm
      · contradiction
    · contradiction
  · rintro rfl
    have len : p.bits.length ≤ 309 := by rw [bits_size]; have := p.valid; omega
    have hd : decodeCode p.bits = some p.code := decodeCode_encodeCode _
    have hs : suggest p.code = some p := make_self p
    simp [fromBits, guard, hd, hs, len, Nat.min_eq_right (show p.bits.length ≤ 310 by omega)]

private theorem signed (x : Int) (h : -64 ≤ x ∧ x < 64) : sign7 (digit x) = x := by
  have ht : (digit x).toNat = (x % 128).toNat := Nat.mod_eq_of_lt (by omega)
  unfold sign7
  rw [ht]
  split <;> omega

theorem costs (p : Clamp) (f : Form) :
    ((p.emit f).length, (p.tree f).depth) = match f with
      | .nested => (57,2)
      | .eager => (51,5)
      | .reordered => (51,4) := by
  cases f <;> rfl

theorem lift_emit (p : Clamp) (f : Form) : lift (p.emit f) = some (p,f) := by
  have len : (p.emit f).length ≤ 57 := by cases f <;> exact Nat.le_of_ble_eq_true rfl
  have tag : (probe (p.emit f)).1 = f := by cases f <;> rfl
  have l : (p.emit f)[(probe (p.emit f)).2.1]? = some (digit p.lo) := by cases f <;> rfl
  have h : (p.emit f)[(probe (p.emit f)).2.2]? = some (digit p.hi) := by cases f <;> rfl
  have := p.valid
  simp [lift, guard, len, Nat.min_eq_right (show (p.emit f).length ≤ 58 by omega),
    l, h, signed p.lo (by omega), signed p.hi (by omega), make_self, tag]

theorem lift_iff {b : Bytes} {p : Clamp} {f : Form} :
    lift b = some (p,f) ↔ b = p.emit f := by
  refine ⟨fun h => ?_, by rintro rfl; exact lift_emit p f⟩
  simp [lift, guard] at h
  split at h
  · rw [Option.bind_some] at h
    obtain ⟨l,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      assumption
    · contradiction
  · contradiction

theorem eval_tree (p : Clamp) (f : Form) (x : Int) : (p.tree f).eval x = p.value x := by
  have := p.valid
  rw [value_eq]
  cases f <;> simp [tree, Term.eval, signed p.lo (by omega), signed p.hi (by omega)] <;>
    (repeat split) <;> omega

theorem depth_sufficient (t : Term) (x : Int) (cap : Nat) (ok : t.depth ≤ cap) :
    t.execute x cap = some (t.eval x) := by
  induction t generalizing cap with
  | get | lit =>
    simp only [Term.depth] at ok
    simp [Term.execute, Term.eval, show cap ≠ 0 by omega]
  | lt a b ia ib =>
    simp only [Term.depth] at ok
    simp [Term.execute, Term.eval, ia cap (by omega), ib (cap-1) (by omega)]
  | branch c t e ic it ie =>
    simp only [Term.depth] at ok
    simp [Term.execute, Term.eval, ic cap (by omega), it cap (by omega), ie cap (by omega)]
    split <;> rfl
  | sel t e c it ie ic =>
    simp only [Term.depth] at ok
    simp [Term.execute, Term.eval, it cap (by omega), ie (cap-1) (by omega),
      ic (cap-2) (by omega)]

/-- The static bound is also necessary on every input to these schedules. -/
theorem execute_iff (p : Clamp) (f : Form) (x : Int) (cap : Nat) :
    (p.tree f).execute x cap =
      if (p.tree f).depth ≤ cap then some (p.value x) else none := by
  split
  · rename_i ok
    rw [depth_sufficient _ _ _ ok, eval_tree]
  · rename_i bad
    cases f
    · change ¬ 2 ≤ cap at bad
      have : cap = 0 ∨ cap = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    · change ¬ 5 ≤ cap at bad
      have : cap = 0 ∨ cap = 1 ∨ cap = 2 ∨ cap = 3 ∨ cap = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    · change ¬ 4 ≤ cap at bad
      have : cap = 0 ∨ cap = 1 ∨ cap = 2 ∨ cap = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem run_emit (p : Clamp) (f : Form) (x : Int) :
    Clamp.run (p.emit f) x =
      if -2147483648 ≤ x ∧ x < 2147483648 then some (p.value x) else none := by
  unfold Clamp.run guard
  split <;> simp [lift_emit, eval_tree]

theorem identify {p q : Clamp}
    (left : p.value (-2147483648) = q.value (-2147483648))
    (right : p.value 2147483647 = q.value 2147483647) : p = q := by
  rw [value_eq, value_eq] at left right
  have hp := p.valid
  have hq := q.valid
  have l : p.lo = q.lo := by omega
  have h : p.hi = q.hi := by omega
  cases p; cases q
  simp_all

theorem check_iff {p : Clamp} {b : Bytes} {cap : Nat} {a : Pareto.Cost 2} :
    check p cap b = some a ↔ ∃ f : Form, b = p.emit f ∧ (p.tree f).depth ≤ cap ∧
      a = fun i => if i.val = 0 then (b.length : Int) else ((p.tree f).depth : Int) := by
  constructor
  · intro h
    obtain ⟨⟨q,f⟩,hl,h⟩ := Option.bind_eq_some_iff.mp h
    simp [guard] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨rfl,le⟩ := ok
      exact ⟨f,lift_iff.mp hl,le,by simp⟩
    · contradiction
  · rintro ⟨f,rfl,ok,rfl⟩
    simp [check, guard, lift_emit, ok]

theorem recompile_iff {cap : Nat} {b out : Bytes} :
    recompile cap b = some out ↔ ∃ p : Clamp, ∃ f : Form,
      b = p.emit f ∧ (p.tree f).depth ≤ cap ∧ out = p.emit (best cap) := by
  constructor
  · intro h
    obtain ⟨⟨p,f⟩,hl,h⟩ := Option.bind_eq_some_iff.mp h
    simp [guard] at h
    split at h
    · cases h
      exact ⟨p,f,lift_iff.mp hl,by assumption,rfl⟩
    · contradiction
  · rintro ⟨p,f,rfl,ok,rfl⟩
    simp [recompile, lift_emit, guard, ok]

/-- Complete module size first, operand depth breaks equal-size ties. -/
theorem minimum (p : Clamp) (cap : Nat) (hc : 2 ≤ cap) (q : Clamp) (f : Form)
    (ok : (q.tree f).depth ≤ cap)
    (same : ∀ x, Clamp.run (q.emit f) x = Clamp.run (p.emit .nested) x) :
    q = p ∧ (p.tree (best cap)).depth ≤ cap ∧
    ((p.emit (best cap)).length < (q.emit f).length ∨
      ((p.emit (best cap)).length = (q.emit f).length ∧
       (p.tree (best cap)).depth ≤ (q.tree f).depth)) := by
  have eq : q = p := by
    apply identify
    · simpa [run_emit] using same (-2147483648)
    · simpa [run_emit] using same 2147483647
  subst q
  refine ⟨rfl, ?_⟩
  have sz (g : Form) := congrArg Prod.fst (costs p g)
  have dep (g : Form) := congrArg Prod.snd (costs p g)
  dsimp only at sz dep
  unfold best
  split <;> cases f <;> simp [sz, dep] at ok ⊢ <;> omega

theorem recompile_sound {cap : Nat} {b out : Bytes} (h : recompile cap b = some out) :
    ∃ p : Clamp, ∃ f : Form, b = p.emit f ∧ out = p.emit (best cap) ∧
      (p.tree (best cap)).depth ≤ cap ∧ out.length ≤ b.length ∧
      (∀ x, Clamp.run out x = Clamp.run b x) ∧
      (∀ x : Int, -2147483648 ≤ x → x < 2147483648 → ∀ m k : Nat, 5 ≤ m →
        (p.tree f).execute x cap = some (p.value x) ∧
        (p.tree (best cap)).execute x cap = some (p.value x) ∧
        Clamp.run out x = some (p.value x) ∧
        runEncoded m (11 + k) [.int x] p.bits = some (.inl (.ok (.int (p.value x))))) := by
  obtain ⟨p,f,rfl,ok,rfl⟩ := recompile_iff.mp h
  have hc : 2 ≤ cap := Nat.le_trans (by cases f <;> exact Nat.le_of_ble_eq_true rfl) ok
  obtain ⟨_,dst,smaller⟩ := minimum p cap hc p f ok (fun x => by rw [run_emit, run_emit])
  refine ⟨p,f,rfl,rfl,dst,by omega,fun x => by rw [run_emit, run_emit],?_⟩
  intro x lo hi m k hm
  rw [execute_iff, execute_iff, run_emit, ite_eq_left ok, ite_eq_left dst,
    ite_eq_left ⟨lo,hi⟩]
  exact ⟨rfl,rfl,rfl,run_bits p x m k hm⟩

/-- The closed-form choice survives independent validation against any
pool of submitted bytes containing it, including malformed proposals. -/
theorem on_frontier (p : Clamp) (cap : Nat) (hc : 2 ≤ cap) (pool : List Bytes)
    (mem : p.emit (best cap) ∈ pool) :
    p.emit (best cap) ∈ Pareto.frontier (check p cap) pool := by
  have ok : (p.tree (best cap)).depth ≤ cap :=
    (minimum p cap hc p .nested hc (fun _ => rfl)).2.1
  apply Pareto.frontier_iff.mpr
  refine ⟨mem, _, check_iff.mpr ⟨best cap,rfl,ok,rfl⟩, ?_⟩
  intro b _ a checked dom
  obtain ⟨f,rfl,le,rfl⟩ := check_iff.mp checked
  obtain ⟨weak,i,strict⟩ := (Pareto.dominates_iff ..).mp dom
  have bytes := weak 0
  simp only [Fin.val_zero, ↓reduceIte] at bytes
  have e := (minimum p cap hc p f le (fun x => by rw [run_emit,run_emit])).2.2
  split at strict <;> omega

end AxiomProofs.Recompile.Clamp
