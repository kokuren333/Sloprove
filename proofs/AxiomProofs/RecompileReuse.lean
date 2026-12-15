import AxiomLang.RecompileReuse
import AxiomProofs.RecompilePreflight

/-! # Reusing admission preserves fresh dispatch and saves exactly one preflight -/

open AxiomVM Recompile.Neural Recompile.Hosted Recompile.Hosted.Preflight
open Recompile.Hosted.Reuse

namespace AxiomProofs.Recompile.Hosted.Reuse

theorem cold_eq (q : Request) (old : Journal) (veto : Bool) :
    ((cold q old veto).receipt, (prepare q).2) =
      Preflight.run q.policy q.input q.src q.dst old veto := by
  obtain ⟨c,x,j,p⟩ := q
  simp only [cold, prepare, Preflight.run]
  split
  · split
    · cases h : (scan j.1).1 with
      | none => rfl
      | some triple =>
        obtain ⟨t,a,b⟩ := triple
        simp only [invoke]
        cases (walk c x j.2 (code t (.twin a b)) []).1 <;> rfl
    · rfl
  · rfl

private theorem scan_exact {bs : List Bool} {t a b : Int}
    (h : (scan bs).1 = some (t,a,b)) : bs.length ≤ 256 ∧ (scan bs).2 = 21 := by
  rw [Preflight.scan_eq] at h
  obtain ⟨rfl, size⟩ := Neural.bits_lift h
  refine ⟨size, ?_⟩
  unfold scan
  rw [ite_eq_left (by simp only [List.length_take]; omega)]
  apply (Preflight.parse_spec ..).2.2 (code t (.twin a b))
  rw [(Preflight.parse_spec ..).1]
  exact decodeCodeFuel_encodeCode _ _ (Nat.le_refl 21)

private theorem offer_exact {c : Policy} {x : Int} {f : Nat} {p : Job} {r : Reply}
    {dst : List Instr} (h : (offer c x f p r dst).1 = true) :
    p.1.length ≤ 256 ∧ (offer c x f p r dst).2 = dst.length ∧
    ∀ j : Job, j.2 = f → recompile c.slots f j.1 = some (encodeCode dst, f - 11) →
      eligible c x j p r = true := by
  unfold offer at *
  repeat' split at h <;> try contradiction
  rename_i auth size eq
  rw [ite_eq_left auth, ite_eq_left size, ite_eq_left eq]
  simp only [List.length_take] at size
  have good : (walk c x p.2 dst []).1 = some r := of_decide_eq_true h
  refine ⟨by omega, (Preflight.walk_spec ..).2.2 r good, ?_⟩
  intro j fuel rewrite
  rw [(Preflight.walk_spec ..).1] at good
  have hd : decodeCode p.1 = some dst := by rw [← eq]; exact decodeCode_encodeCode _
  simp only [eligible, auth, ↓reduceIte, List.length_take, size, fuel, rewrite, eq,
    inspect, hd, Option.bind_some, good, decide_true, and_self]

/-- The slot cannot retain arbitrary rejected bitstreams. Both cold
counters attain their respective ceilings on every stored request. -/
theorem entry_spec (e : Entry) :
    e.key.policy.canRead = true ∧ e.key.policy.canPublish = true ∧
    e.key.src.1.length ≤ 256 ∧ e.key.dst.1.length ≤ 256 ∧
    (prepare e.key).2 = (21,31) ∧
    ∃ r, reference e.key.policy e.key.input e.key.src = some r ∧
      eligible e.key.policy e.key.input e.key.src e.key.dst r = true := by
  obtain ⟨⟨c,x,j,p⟩,plan,h,ok⟩ := e
  simp only [prepare] at h ⊢
  split at h
  · rename_i auth
    split at h
    · rename_i mag
      rw [ite_eq_left auth, ite_eq_left mag]
      cases hs : (scan j.1).1 with
      | none => simp [hs] at h
      | some triple =>
        obtain ⟨t,a,b⟩ := triple
        simp only [hs] at h
        cases hw : (walk c x j.2 (code t (.twin a b)) []).1 with
        | none => simp [hw] at h
        | some r =>
          simp only [hw, Option.some.injEq] at h
          subst plan
          obtain ⟨src,d⟩ := scan_exact hs
          obtain ⟨dst,s,trial⟩ := offer_exact ok
          refine ⟨auth.1, auth.2.1, src, dst, ?_, r, ?_, trial j rfl ?_⟩
          · simp only [hw,d,(Preflight.walk_spec ..).2.2 r hw,s]
            rfl
          · rw [Preflight.scan_eq] at hs
            rw [(Preflight.walk_spec ..).1] at hw
            have hd : decodeCode j.1 = some (code t (.twin a b)) := by
              rw [(Neural.bits_lift hs).1]
              exact decodeCode_encodeCode _
            simp only [reference, guard, auth, and_self, mag, ↓reduceIte, pure, bind,
              Option.bind, hs, inspect, hd, hw]
          · rw [Preflight.scan_eq] at hs
            simp only [recompile, guard, auth.2.2.2, and_self, ↓reduceIte, pure, bind,
              Option.bind, hs, bits]
    · contradiction
  · contradiction

theorem hit_iff (e : Entry) (q : Request) (old : Journal) (veto : Bool) :
    (Reuse.run (some e) q old veto).hit = true ↔ q = e.key := by
  obtain ⟨read,publish,_⟩ := entry_spec e
  simp only [Reuse.run]
  split
  · rename_i h
    exact iff_of_true rfl h.2.2
  · rename_i miss
    exact iff_of_false (by simp [cold]) fun eq => miss ⟨eq ▸ read,eq ▸ publish,eq⟩

/-- Receipt and cost refinement for any prior slot, including stale entries. -/
theorem savings (slot : Option Entry) (q : Request) (old : Journal) (veto : Bool) :
    let out := Reuse.run slot q old veto
    (out.receipt, out.decodes + 21 * out.hit.toNat, out.simulations + 31 * out.hit.toNat) =
      Preflight.run q.policy q.input q.src q.dst old veto := by
  rw [← cold_eq]
  cases slot with
  | none => rfl
  | some e =>
    simp only [Reuse.run]
    split
    · rename_i h
      rw [h.2.2]
      have cost := (entry_spec e).2.2.2.2.1
      simp only [cold, e.checked, Option.bind_some, cost]
      rfl
    · rfl

theorem run_eq (slot : Option Entry) (q : Request) (old : Journal) (veto : Bool) :
    (Reuse.run slot q old veto).receipt =
      dispatch q.policy q.input q.src q.dst old veto := by
  rw [← Preflight.run_eq]
  exact congrArg Prod.fst (savings slot q old veto)

/-- A warm veto still pays for both executions and publishes just once. -/
theorem warm (e : Entry) (old : Journal) :
    ∃ r, (Reuse.run (some e) e.key old false).receipt = some ⟨r :: old,10⟩ ∧
         (Reuse.run (some e) e.key old true).receipt = some ⟨r :: old,31⟩ := by
  obtain ⟨r,ref,ok⟩ := (entry_spec e).2.2.2.2.2
  rw [run_eq, run_eq]
  obtain ⟨commit,retry,_⟩ := rollback ref ok old
  exact ⟨r,commit,retry⟩

private theorem save_key (q : Request) (p : Option Plan) (h : (prepare q).1 = p) :
    (save q p h).map Entry.key = if p.any Plan.replace then some q else none := by
  cases p with
  | none => rfl
  | some plan =>
    simp only [save, Option.any_some]
    split <;> rfl

/-- A refusal or fallback evicts the previous entry. A successful offer
can be reused even if the external veto for this invocation is set. -/
theorem next_key (slot : Option Entry) (q : Request) (old : Journal) (veto : Bool) :
    (Reuse.run slot q old veto).next.map Entry.key =
      if (prepare q).1.any Plan.replace then some q else none := by
  cases slot with
  | none => exact save_key _ _ rfl
  | some e =>
    simp only [Reuse.run]
    split
    · rename_i h
      simp only [h.2.2, e.checked, Option.any_some, e.accepted, ↓reduceIte, Option.map_some]
    · exact save_key _ _ rfl

/-- Least uniform ceiling for the two retained v0 payloads together.
This excludes metadata, list representation and unbounded integer widths. -/
theorem payload_iff (limit : Nat) :
    (∀ e : Entry, e.key.src.1.length + e.key.dst.1.length ≤ limit) ↔ 458 ≤ limit := by
  constructor
  · intro all
    let q : Request := ⟨⟨5,152,31,true,true,true,true,false⟩,0,
      (bits 0 (.twin 76 76),21),(bits 0 (.single 152),10)⟩
    have check : (prepare q).1 = some ⟨0,76,76,true⟩ := by
      simp only [prepare, q, Preflight.scan_eq,
        Neural.lift_bits 0 76 76 (by rw [Neural.bits_size]; decide), offer,
        List.length_take, Neural.bits_size]
      rfl
    have bound := all ⟨q,⟨0,76,76,true⟩,check,rfl⟩
    simp only [q, Neural.bits_size] at bound
    exact bound
  · intro bound e
    obtain ⟨_,_,src,_,_,r,_,ok⟩ := entry_spec e
    obtain ⟨_,_,_,_,_,smaller,_⟩ := eligible_sound ok
    omega

end AxiomProofs.Recompile.Hosted.Reuse
