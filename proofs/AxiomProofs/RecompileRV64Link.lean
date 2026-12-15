import AxiomLang.RecompileRV64Link
import AxiomProofs.RecompileRV64

open Recompile Recompile.RV64 Recompile.RV64.Link
open Recompile.Wasm (Bytes)

namespace AxiomProofs.Recompile.RV64.Link

/-- The interpreter can reject only on word shape or fuel. -/
theorem validity (bs : Bytes) (n : Nat) (a t c s : Reg) :
    (exec bs n a t).isSome = (exec bs n c s).isSome := by
  induction bs, n, a, t using exec.induct generalizing c s with
  | case1 => rfl
  | case2 u v lo hi rest k a t ih =>
    simp only [exec.eq_2, step]
    split
    · exact ih _ _ _ _
    split
    · exact ih _ _ _ _
    split
    · exact ih _ _ _ _
    · rfl
  | case3 => simp [exec.eq_3]

private theorem valid_of_inspect {bs : Bytes} {n : Nat} {free : Bool}
    (ok : inspect bs n = some free) (a t : Reg) : (exec bs n a t).isSome = true := by
  rw [validity bs n a t 0 0]
  simp only [inspect] at ok
  split at ok
  · assumption
  · cases ok

private def Bit (x : Reg) := x = 0 ∨ x = 1

private theorem bit_less (a t : Reg) : Bit (less a t) := by
  unfold Bit less
  split <;> simp

/-- Between the probes, a0 is always one of their two a0 values.
SLT reads the unknown scratch, but the extremes force 0 and 1.
ADDI collapses the scratch difference. SLTI preserves membership. -/
private theorem between (bs : Bytes) (n : Nat) (a b : Reg) (ha : Bit a) (hb : Bit b)
    (eq : exec bs n a 0 = exec bs n b 2) (c t : Reg) (hc : c = a ∨ c = b) :
    exec bs n c t = exec bs n a 0 := by
  induction bs, n, a, b using exec.induct generalizing c t with
  | case1 =>
    have bad : (0 : Reg) = 2 := congrArg (fun r => r.2.1) (Option.some.inj eq)
    exact absurd bad (by decide)
  | case2 u v lo hi rest k a b ih =>
    simp only [exec.eq_2, step] at eq ⊢
    split at eq <;> rename_i h
    · simp only [ite_eq_left h]
      rcases hc with rfl | rfl
      · rfl
      · exact eq.symm
    simp only [ite_eq_right h]
    split at eq <;> rename_i j
    · simp only [ite_eq_left j]
      apply ih (less a 0) (less b 2) (bit_less ..) (bit_less ..) eq (less c t) t
      have e : less a 0 = 0 := by rcases ha with rfl | rfl <;> decide
      have f : less b 2 = 1 := by rcases hb with rfl | rfl <;> decide
      rw [e,f]
      exact bit_less _ _
    simp only [ite_eq_right j]
    split at eq <;> rename_i l
    · simp only [ite_eq_left l]
      simp only [bind, Option.bind] at eq ⊢
      exact ih _ _ (bit_less ..) (bit_less ..) eq _ _ (by
        rcases hc with rfl | rfl <;> simp)
    · simp only [ite_eq_right l]
  | case3 => simp [exec.eq_3]

/-- A successful prefix can be followed by any bytes at its residual fuel. -/
theorem fallthrough {bs : Bytes} {n k : Nat} {a t c s : Reg}
    (ok : exec bs n a t = some (c,s,k)) (tail : Bytes) :
    exec (bs ++ tail) n a t = exec tail k c s := by
  induction bs, n, a, t using exec.induct with
  | case1 => cases ok; rfl
  | case2 u v lo hi rest m a t ih =>
    rw [exec.eq_2] at ok
    obtain ⟨⟨x,y⟩,hs,he⟩ := Option.bind_eq_some_iff.mp ok
    simp only [List.cons_append, exec.eq_2, hs, bind, Option.bind]
    exact ih x y he
  | case3 => simp [exec.eq_3] at ok

theorem joined (p : Mask) (f : Form) (tail : Bytes) (n : Nat) (x : Int)
    (hl : -2147483648 ≤ x) (hu : x < 2147483648) (t : Reg) :
    exec (emit p f ++ tail) (n + cost f) (word x) t =
      exec tail n (word (p.value x)) (if f = .pair then word p.cut else t) :=
  fallthrough (exec_emit p f x hl hu t n) tail

/-- Only the prefix form is variable. Both outputs include the same tail. -/
def Equivalent (p : Mask) (tail : Bytes) (n : Nat) (f g : Form) : Prop :=
  ∀ x : Int, -2147483648 ≤ x → x < 2147483648 → ∀ t : Reg,
    exec (emit p f ++ tail) (n + cost f) (word x) t =
    exec (emit p g ++ tail) (n + cost g) (word x) t

/-- Exact decision on valid callers, including reads whose effects disappear. -/
theorem inspect_iff {tail : Bytes} {n : Nat} {free : Bool}
    (ok : inspect tail n = some free) (p : Mask) :
    free = true ↔ Equivalent p tail n .pair .single := by
  simp only [inspect] at ok
  split at ok
  · cases ok
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨e0,e1⟩ x hl hu t
      rw [joined p _ _ _ x hl hu, joined p _ _ _ x hl hu]
      have h : Bit (word (p.value x)) := by rw [Mask.value_eq]; split <;> simp [Bit, word]
      have e : exec tail n (word (p.value x)) 0 = exec tail n (word (p.value x)) 2 := by
        rcases h with h | h <;> rw [h]
        · exact e0
        · exact e1
      exact (between tail n _ _ h h e _ (word p.cut) (.inl rfl)).trans
        (between tail n _ _ h h e _ t (.inl rfl)).symm
    · intro equiv
      have test (x : Int) (hl : -2147483648 ≤ x) (hu : x < 2147483648) :
          exec tail n (word (p.value x)) 0 = exec tail n (word (p.value x)) 2 := by
        have e := equiv x hl hu 0
        have f := equiv x hl hu 2
        -- Both pair executions start the caller with the same scratch.
        simp only [joined p _ _ _ x hl hu] at e f
        exact e.symm.trans f
      have bounds : -64 ≤ p.cut ∧ p.cut < 64 := of_decide_eq_true p.fits
      have z := test p.cut (by omega) (by omega)
      have o := test (p.cut - 1) (by omega) (by omega)
      rw [Mask.value_eq, ite_eq_right (by omega)] at z
      rw [Mask.value_eq, ite_eq_left (by omega)] at o
      exact ⟨z,o⟩
  · cases ok

theorem link_iff {block tail out : Bytes} {fuel assigned : Nat} :
    link block tail fuel = some (out,assigned) ↔
    tail.length ≤ 32 ∧ ∃ p f n free, block = emit p f ∧ fuel = n + cost f ∧
      inspect tail n = some free ∧
      out = emit p (if free then .single else f) ++ tail ∧
      assigned = n + cost (if free then .single else f) := by
  by_cases h : tail.length ≤ 32
  · have cap : min 33 tail.length ≤ 32 := by omega
    rw [and_iff_right h]
    constructor
    · intro ok
      cases hb : lift block with
      | none => simp [link, guard, cap, hb] at ok
      | some pf =>
        obtain ⟨p,f⟩ := pf
        by_cases fit : cost f ≤ fuel
        · cases hi : inspect tail (fuel - cost f) with
          | none => simp [link, guard, cap, hb, fit, hi] at ok
          | some free =>
            simp [link, guard, cap, hb, fit, hi] at ok
            exact ⟨p,f,_,free,emit_lift hb,(Nat.sub_add_cancel fit).symm,hi,
              ok.1.symm,ok.2.symm⟩
        · simp [link, guard, cap, hb, fit] at ok; cases ok
    · rintro ⟨p,f,n,free,rfl,rfl,hi,rfl,rfl⟩
      simp [link, guard, cap, lift_emit, hi]
  · have cap : ¬min 33 tail.length ≤ 32 := by omega
    simp [link, guard, cap, h]
    intro bad; cases bad

/-- Refusal includes every unsupported or underfunded suffix, even if
shortening the mask first would have made the suffix fit. -/
theorem accepted_iff (block tail : Bytes) (fuel : Nat) :
    (link block tail fuel).isSome = true ↔
    tail.length ≤ 32 ∧ ∃ p f n, block = emit p f ∧ fuel = n + cost f ∧
      ∀ a t, (exec tail n a t).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨out,assigned⟩,ok⟩
    obtain ⟨cap,p,f,n,free,hb,hf,hi,_⟩ := link_iff.mp ok
    exact ⟨cap,p,f,n,hb,hf,valid_of_inspect hi⟩
  · rintro ⟨cap,p,f,n,hb,hf,valid⟩
    have hv : (inspect tail n).isSome = true := by simp [inspect, valid]
    obtain ⟨free,hi⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨(_,_), link_iff.mpr ⟨cap,p,f,n,free,hb,hf,hi,rfl,rfl⟩⟩

/-- Both linked images terminate successfully with identical registers and
spare fuel. Minimize bytes over the two forms of this same lifted mask. -/
theorem link_optimal {block tail out : Bytes} {fuel assigned : Nat}
    (ok : link block tail fuel = some (out,assigned)) :
    ∃ p f n g, block = emit p f ∧ fuel = n + cost f ∧
      out = emit p g ++ tail ∧ assigned = n + cost g ∧ assigned ≤ fuel ∧
      out.length = 4 * cost g + tail.length ∧
      (∀ x : Int, -2147483648 ≤ x → x < 2147483648 → ∀ t : Reg, ∃ a s k,
        exec (block ++ tail) fuel (word x) t = some (a,s,k) ∧
        exec out assigned (word x) t = some (a,s,k) ∧ tail.length + 4*k = 4*n) ∧
      (∀ alt, Equivalent p tail n f alt → out.length ≤ (emit p alt ++ tail).length) := by
  obtain ⟨_,p,f,n,free,rfl,rfl,hi,rfl,rfl⟩ := link_iff.mp ok
  let g := if free then Form.single else f
  have equiv : Equivalent p tail n f g := by
    cases free <;> cases f
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
    · exact (inspect_iff hi p).mp rfl
    · exact fun _ _ _ _ => rfl
  have len (j : Form) : (emit p j ++ tail).length = 4 * cost j + tail.length := by
    rw [List.length_append]
    cases j <;> rfl
  refine ⟨p,f,n,g,rfl,rfl,rfl,rfl,?_,len g,?_,?_⟩
  · cases free <;> cases f <;> simp [cost]
  · intro x hl hu t
    have e := equiv x hl hu t
    rw [← e, joined p f tail n x hl hu]
    have v := valid_of_inspect hi (word (p.value x)) (if f = .pair then word p.cut else t)
    obtain ⟨⟨a,s,k⟩,he⟩ := Option.isSome_iff_exists.mp v
    exact ⟨a,s,k,he,he,exec_charge he⟩
  · intro alt he
    rw [len, len]
    cases free <;> cases f <;> cases alt <;> simp [cost]
    exact absurd ((inspect_iff hi p).mpr he) (by decide)

end AxiomProofs.Recompile.RV64.Link
