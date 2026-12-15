import AxiomLang.RecompileRV64
import AxiomProofs.RecompileMask

open Recompile Recompile.RV64
open Recompile.Wasm (Bytes)

namespace AxiomProofs.Recompile.RV64

/-- Match the shared expression on sign-extended i32 inputs. Preserve
spare fuel and any required scratch observation of the original form. -/
def Meets (p : Mask) (f : Form) (live : Bool) (b : Bytes) (fuel k : Nat) : Prop :=
  ∀ x : Int, -2147483648 ≤ x → x < 2147483648 → ∀ t : Reg,
    ∃ r, exec b fuel (word x) t = some (word (p.value x), r, k) ∧
         (live = true → r = if f = .pair then word p.cut else t)

private theorem bounds (p : Mask) : -64 ≤ p.cut ∧ p.cut < 64 :=
  of_decide_eq_true p.fits

private theorem low_nat (p : Mask) (n : Nat) (h : n < 16) :
    (low p n).toNat = n + 16 * (p.cut % 16).toNat :=
  Nat.mod_eq_of_lt (by omega)

theorem immediate_low (p : Mask) (n : Nat) (h : n < 16) :
    immediate (low p n) (high p) = p.cut := by
  have hi : (high p).toNat = ((p.cut % 4096) / 16).toNat :=
    Nat.mod_eq_of_lt (by omega)
  have := bounds p
  unfold immediate
  rw [hi, low_nat p n h]
  dsimp only
  split <;> omega

private theorem signed (x : Int) (hl : -2147483648 ≤ x) (hu : x < 2147483648) :
    (word x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by decide)
  all_goals omega

private theorem less_value (p : Mask) (x : Int) (hl : -2147483648 ≤ x) (hu : x < 2147483648) :
    less (word x) (word p.cut) = word (p.value x) := by
  have := bounds p
  rw [less, signed x hl hu, signed p.cut (by omega) (by omega), Mask.value_eq]
  split <;> rfl

theorem exec_emit (p : Mask) (f : Form) (x : Int) (hl : -2147483648 ≤ x)
    (hu : x < 2147483648) (t : Reg) (k : Nat) :
    exec (emit p f) (k + cost f) (word x) t =
      some (word (p.value x), if f = .pair then word p.cut else t, k) := by
  have l0 : (low p 0).toNat % 16 = 0 := by rw [low_nat p 0 (by decide)]; omega
  have l5 : (low p 5).toNat % 16 = 5 := by rw [low_nat p 5 (by decide)]; omega
  cases f <;> simp [emit, cost, exec, step, l0, l5, immediate_low p 0 (by decide),
    immediate_low p 5 (by decide), less_value p x hl hu]

theorem lift_emit (p : Mask) (f : Form) : lift (emit p f) = some (p,f) := by
  have hc : Mask.ofCut p.cut = some p := by simp [Mask.ofCut, p.fits]
  cases f <;> simp [lift, emit, guard, immediate_low p 0 (by decide),
    immediate_low p 5 (by decide), hc]

theorem emit_lift {b : Bytes} {p : Mask} {f : Form} (h : lift b = some (p,f)) :
    b = emit p f := by
  simp [lift, guard] at h
  split at h
  · rw [Option.bind_some] at h
    obtain ⟨lo, _, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hi, _, ht⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨q, _, hq⟩ := Option.bind_eq_some_iff.mp ht
    generalize (if b.length = 8 then Form.pair else Form.single) = g at hq
    split at hq
    · cases hq
      assumption
    · cases hq
  · cases h

theorem exec_charge {b : Bytes} {fuel k : Nat} {a t a' t' : Reg}
    (ok : exec b fuel a t = some (a',t',k)) : b.length + 4 * k = 4 * fuel := by
  unfold exec at ok
  split at ok
  · cases ok; simp
  · obtain ⟨⟨c,d⟩,_,he⟩ := Option.bind_eq_some_iff.mp ok
    have := exec_charge he
    simp only [List.length_cons]
    omega
  · cases ok
termination_by b.length

private theorem step_frame {u v l h : UInt8} {a t a' t' : Reg}
    (ok : step u v l h a t = some (a',t')) : a' = a ∨ t' = t := by
  unfold step at ok
  split at ok
  · cases ok; exact .inl rfl
  split at ok
  · exact .inr (congrArg Prod.snd (Option.some.inj ok)).symm
  split at ok
  · exact .inr (congrArg Prod.snd (Option.some.inj ok)).symm
  cases ok

private theorem short {b : Bytes} {fuel k : Nat} {a t a' t' : Reg}
    (ok : exec b fuel a t = some (a',t',k)) (h : b.length < 4) : a' = a ∧ t' = t := by
  unfold exec at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  · simp at h; omega
  · cases ok

private theorem frame {b : Bytes} {fuel k : Nat} {a t a' t' : Reg}
    (ok : exec b fuel a t = some (a',t',k)) (h : b.length < 8) : a' = a ∨ t' = t := by
  unfold exec at ok
  split at ok
  · cases ok; exact .inl rfl
  · obtain ⟨⟨c,d⟩,hs,he⟩ := Option.bind_eq_some_iff.mp ok
    simp at h
    obtain ⟨rfl,rfl⟩ := short he (by omega)
    exact step_frame hs
  · cases ok

/-- The single input a0 = 2 with a1 = 100 forces both writes when
the pair's scratch output is live. No restriction to the lifter grammar. -/
theorem lower {p : Mask} {f : Form} {live : Bool} {b : Bytes} {fuel k : Nat}
    (h : Meets p f live b fuel k) :
    4 * cost (if live then f else .single) ≤ b.length := by
  obtain ⟨r,he,hr⟩ := h 2 (by decide) (by decide) (word 100)
  have ne : word (p.value 2) ≠ word 2 := by rw [Mask.value_eq]; split <;> decide
  have four : 4 ≤ b.length := by
    apply Nat.le_of_not_gt; intro lt
    exact ne (short he lt).1
  cases live
  · exact four
  cases f
  · change 8 ≤ b.length
    apply Nat.le_of_not_gt; intro lt
    have eq := (hr rfl).symm.trans ((frame he lt).resolve_left ne)
    change word p.cut = word 100 at eq
    have := bounds p
    have bad := congrArg BitVec.toInt eq
    rw [signed p.cut (by omega) (by omega), signed 100 (by decide) (by decide)] at bad
    omega
  · exact four

theorem minimum (p : Mask) (f : Form) (live : Bool) (k : Nat) :
    let g := if live then f else Form.single
    Meets p f live (emit p g) (k + cost g) k ∧
    (emit p g).length = 4 * cost g ∧
    ∀ b fuel, Meets p f live b fuel k → (emit p g).length ≤ b.length := by
  intro g
  have size : (emit p g).length = 4 * cost g := by cases g <;> rfl
  refine ⟨?_, size, fun b fuel h => by rw [size]; exact lower h⟩
  intro x hl hu t
  exact ⟨_, exec_emit p g x hl hu t k, fun h => by simp [g,h]⟩

theorem recompile_emit (p : Mask) (f : Form) (live : Bool) (fuel : Nat) :
    recompile (emit p f) live fuel =
      if cost f ≤ fuel then
        let g := if live then f else Form.single
        some (emit p g, fuel - cost f + cost g)
      else none := by
  by_cases h : cost f ≤ fuel <;> simp [recompile, lift_emit, guard, h]

theorem recompile_iff {b out : Bytes} {live : Bool} {fuel assigned : Nat} :
    recompile b live fuel = some (out,assigned) ↔
    ∃ p f k, b = emit p f ∧ fuel = k + cost f ∧
      out = emit p (if live then f else .single) ∧
      assigned = k + cost (if live then f else .single) := by
  constructor
  · intro ok
    cases h : lift b with
    | none => simp [recompile, h] at ok
    | some pf =>
      obtain ⟨p,f⟩ := pf
      rw [emit_lift h, recompile_emit] at ok
      split at ok
      · rename_i fits
        cases ok
        exact ⟨p,f,_,emit_lift h,(Nat.sub_add_cancel fits).symm,rfl,rfl⟩
      · cases ok
  · rintro ⟨p,f,k,rfl,rfl,rfl,rfl⟩
    simp [recompile_emit]

/-- Any successful recompile recovers the original block, preserves
the observation at the translated budget and attains the byte bound. -/
theorem recompile_sound {b out : Bytes} {live : Bool} {fuel assigned : Nat}
    (ok : recompile b live fuel = some (out,assigned)) :
    ∃ p f k, b = emit p f ∧ fuel = k + cost f ∧ assigned ≤ fuel ∧
      Meets p f live b fuel k ∧ Meets p f live out assigned k ∧
      (∀ c n, Meets p f live c n k → out.length ≤ c.length) ∧
      (∀ x m, AxiomVM.runEncoded (m + 3) (k + 6) [.int x] p.bits =
        some (.inl (.ok (.int (p.value x))))) := by
  obtain ⟨p,f,k,rfl,rfl,rfl,rfl⟩ := recompile_iff.mp ok
  have opt := minimum p f live k
  refine ⟨p,f,k,rfl,rfl,?_,?_,opt.1,opt.2.2,fun x m => Mask.run_bits p x m k⟩
  · cases live <;> cases f <;> simp [cost]
  · intro x hl hu t
    exact ⟨_, exec_emit p f x hl hu t k, fun _ => rfl⟩

end AxiomProofs.Recompile.RV64
