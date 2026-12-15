import AxiomLang.RecompileRV64Predicate
import AxiomProofs.RecompileRV64Schedule

open AxiomLang Recompile Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.Wasm (Bytes)

namespace AxiomProofs.Recompile.RV64.Predicate

private theorem decode_encode (d : Fin 10) : decode (encode d) = some (raw d) := by
  have back : ((encode d)[8]?.getD 0).toNat - 48 = d.val := by
    change (48 + d.val) % 256 - 48 = d.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  unfold decode
  simp only [back, d.isLt, ↓reduceDIte]
  exact ite_eq_left rfl

theorem decode_iff {b : Bytes} {r : Raw} :
    decode b = some r ↔ ∃ d : Fin 10, b = encode d ∧ r = raw d := by
  constructor
  · unfold decode
    dsimp only
    split
    · rename_i h
      split
      · rename_i he
        have len := congrArg List.length he
        rw [List.length_take] at len
        change min 10 b.length = 9 at len
        rw [List.take_of_length_le (by omega)] at he
        intro eq
        exact ⟨_, he, (Option.some.inj eq).symm⟩
      · simp
    · simp
  · rintro ⟨d,rfl,rfl⟩
    exact decode_encode d

def comparison (d : Fin 10) : Test := .lt (.var .zero) (.litInt d.val)

theorem infer_erase_exact {b : Bytes} {r : Raw} (h : decode b = some r) :
    ∃ d : Fin 10, b = encode d ∧
      infer [.int] r = some ⟨.bool, comparison d⟩ ∧ (comparison d).erase = r ∧
      r.size = 3 ∧ (inferCounted [.int] r).2 = 8 := by
  obtain ⟨d,rfl,rfl⟩ := decode_iff.mp h
  exact ⟨d,rfl,rfl,rfl,rfl,rfl⟩

theorem checkIntent_iff {b : Bytes} {e : Test} :
    checkIntent b = some e ↔ b = encode 7 ∧ e = comparison 7 := by
  constructor
  · intro h
    obtain ⟨r,dec,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,src,inf,er,_⟩ := infer_erase_exact dec
    rw [inf] at rest
    change (do guard ((comparison d).erase = r ∧ r = .lt (.var 0) (.litInt 7))
               pure (comparison d)) = some e at rest
    simp [guard, er] at rest
    split at rest
    · rename_i pin
      rw [← er] at pin
      change Raw.lt (.var 0) (.litInt d.val) = Raw.lt (.var 0) (.litInt 7) at pin
      simp at pin
      have hd : d = 7 := Fin.ext (by change d.val = 7; omega)
      subst d
      exact ⟨src, (Option.some.inj rest).symm⟩
    · contradiction
  · rintro ⟨rfl,rfl⟩
    rfl

theorem accepted_intent {b : Bytes} {e : Test} (h : checkIntent b = some e) (x : Int) :
    e.eval (.cons x .nil) = decide (x < 7) ∧ Predicate.lower e = mask.source ∧
    AxiomVM.compile (Predicate.lower e) = some mask.code ∧ AxiomVM.budget (Predicate.lower e) = some (6,3) ∧
    AxiomVM.runEncoded 3 6 [.int x] mask.bits =
      some (.inl (.ok (.int (if x < 7 then 1 else 0)))) := by
  obtain ⟨_,rfl⟩ := checkIntent_iff.mp h
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have vm := Mask.run_bits mask x 0 0
  rw [Mask.value_eq] at vm
  exact vm

theorem build_iff {b : Bytes} {p : Mask} :
    build b = some p ↔ b = encode 7 ∧ p = mask := by
  have ok : build (encode 7) = some mask := by
    have h : checkIntent (encode 7) = some (comparison 7) := checkIntent_iff.mpr ⟨rfl,rfl⟩
    simp only [build, h]
    exact Mask.fromBits_bits mask
  constructor
  · intro h
    obtain ⟨e,he,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,_⟩ := checkIntent_iff.mp he
    exact ⟨rfl, Option.some.inj (h.symm.trans ok)⟩
  · rintro ⟨rfl,rfl⟩
    exact ok

theorem accepted_recompile {b : Bytes} {p : Mask} (h : build b = some p) :
    emit p .pair = original ∧ emit p .single = target ∧
    recompile (emit p .pair) false 2 = some (target,1) ∧
    Meets p .pair false original 2 0 ∧ Meets p .pair false target 1 0 ∧
    ∀ c n, Meets p .pair false c n 0 → target.length ≤ c.length := by
  obtain ⟨_,rfl⟩ := build_iff.mp h
  have ok : recompile (emit mask .pair) false 2 = some (target,1) := by
    rw [recompile_emit]
    rfl
  obtain ⟨p,f,k,src,fuel,_,pair,single,least,_⟩ := recompile_sound ok
  have eq := congrArg lift src
  rw [lift_emit, lift_emit] at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  simp [cost] at fuel
  subst k
  exact ⟨rfl,rfl,ok,pair,single,least⟩

theorem ready_iff (b : Bytes) (qs : List Request) :
    ready b qs = true ↔ b = encode 7 ∧ 0 < qs.length ∧ qs.length ≤ 8 ∧
      ∀ q ∈ qs, q.source = original ∧ q.fuel.toNat = 2 ∧ q.live = false ∧
        q.offer = some (target,1) := by
  simp [ready, build_iff, Adaptive.eligible_iff, List.all_eq_true]
  grind

theorem refused_preserves (s : State) (b : Bytes) (qs : List Request) :
    Predicate.replay s b qs = (s, none) ↔ ready b qs = false := by
  cases h : ready b qs <;> simp [Predicate.replay, h]

private theorem observed (s : State) (qs : List Request) (h : qs.all eligible = true) :
    (trace s qs).map (fun r => observe false r.result) =
      qs.map (fun q => some (word (if q.input.toInt < 7 then 1 else 0), 0, 0)) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [List.all_cons] at h
    obtain ⟨hq,tail⟩ := Bool.and_eq_true_iff.mp h
    have v : valid q = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).1).1
    have hs := Adaptive.step_sound s q
    rw [((Adaptive.eligible_iff q).mp hq).2.2.1, Adaptive.reference_eq, ite_eq_left v,
      Mask.value_eq] at hs
    simp only [trace, List.map_cons, hs, ih _ tail]
    rfl

/-- Every sample contributes exactly once, including when a staged single is vetoed. -/
theorem replay_sound {s : State} {b : Bytes} {qs : List Request} {rs : List Report}
    (h : (Predicate.replay s b qs).2 = some rs) :
    b = encode 7 ∧ rs = trace s qs ∧ rs.length = qs.length ∧ rs.length ≤ 8 ∧
    rs.map (fun r => observe false r.result) =
      qs.map (fun q => some (word (if q.input.toInt < 7 then 1 else 0), 0, 0)) ∧
    Schedule.alerts (rs.map (fun r => observe false r.result)) =
      some (qs.filter (fun q => q.input.toInt < 7)).length := by
  cases hr : ready b qs with
  | false => simp [Predicate.replay, hr] at h
  | true =>
    simp only [Predicate.replay, hr, ↓reduceIte, Option.some.injEq] at h
    subst rs
    obtain ⟨src,nonempty,len,contracts⟩ := (ready_iff b qs).mp hr
    have eq := observed s qs (Bool.and_eq_true_iff.mp hr).2
    have n := (Adaptive.trace_sound s qs).1
    refine ⟨src,rfl,n,by omega,eq,?_⟩
    rw [eq]
    clear eq n hr len nonempty contracts
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.map_cons, Schedule.alerts, ih]
      by_cases lt : q.input.toInt < 7 <;>
        simp [lt, word, Nat.add_comm]

/-- Charge extra admission work beyond the pair baseline in the same units. -/
theorem break_even (p : Prices) (extra : Nat) {s : State} {b : Bytes}
    {qs : List Request} {rs : List Report} (h : (Predicate.replay s b qs).2 = some rs) :
    extra + p.total rs < p.baseline qs ↔
      extra + p.setup + (rs.map p.overhead).sum <
        (rs.filter (fun r => r.next.ready)).length * p.wordCost := by
  rw [(replay_sound h).2.1]
  have eq := Adaptive.accounting p s qs
  dsimp only at eq
  omega

/-- For clean calls where a prevalidated single is allowed, its body-only
charge is already a floor on adaptive total cost at equal word prices. -/
theorem static_floor (p : Prices) {s : State} {b : Bytes}
    {qs : List Request} {rs : List Report} (h : (Predicate.replay s b qs).2 = some rs) :
    qs.length * p.wordCost ≤ p.total rs := by
  have eq := (replay_sound h).2.2.2.2.1
  clear h
  unfold Prices.total
  apply Nat.le_add_left_of_le
  induction qs generalizing rs with
  | nil => simp
  | cons q qs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [List.map_cons, List.map_cons] at eq
      obtain ⟨head,tail⟩ := List.cons.inj eq
      have ok : r.result.isSome = true := by
        cases hr : r.result <;> simp [observe, hr] at head ⊢
      specialize ih tail
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons,
        ok, ↓reduceIte]
      split <;> omega

end AxiomProofs.Recompile.RV64.Predicate
