import AxiomLang.RecompilePreflight
import AxiomProofs.RecompileHosted

/-! # Refinement and separate uniform ceilings for hosted preflight -/

open AxiomVM Recompile.Neural Recompile.Hosted Recompile.Hosted.Preflight

namespace AxiomProofs.Recompile.Hosted.Preflight

variable {c : Policy} {x : Int} {j p : Job} {r : Reply} {t a b : Int}

theorem parse_spec (n : Nat) (bs : List Bool) :
    (parseOps n bs).1 = decodeCodeFuel n bs ∧ (parseOps n bs).2 ≤ n ∧
    ∀ ops, (parseOps n bs).1 = some ops → (parseOps n bs).2 = ops.length := by
  induction n generalizing bs with
  | zero => cases bs <;> simp [parseOps, decodeCodeFuel]
  | succ n ih =>
    cases bs with
    | nil => simp [parseOps, decodeCodeFuel]
    | cons bit bs =>
      simp only [parseOps, decodeCodeFuel]
      cases hd : decodeInstr (bit :: bs) with
      | none => simp
      | some pair =>
        obtain ⟨i, rest⟩ := pair
        obtain ⟨eq, le, exactLen⟩ := ih rest
        refine ⟨by simp [eq], Nat.succ_le_succ le, ?_⟩
        intro ops h
        obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [exactLen tail ht]

private theorem identify_shape {ops : List Instr}
    (h : identify ops = some (t,a,b)) : ops = code t (.twin a b) := by
  simp [identify, guard] at h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    assumption
  · contradiction

/-- A quota of 21 cannot exclude any reference in the original language. -/
theorem scan_eq (bs : List Bool) : (scan bs).1 = lift bs := by
  unfold scan
  split
  · rename_i lim
    have full : lift bs = (decodeCode bs).bind identify := by
      simp only [lift, guard, lim, ↓reduceIte]
      rfl
    rw [full]
    apply Option.ext
    rintro ⟨t,a,b⟩
    simp only [Option.bind_eq_some_iff, (parse_spec 21 bs).1]
    constructor
    · rintro ⟨ops,hd,h⟩
      exact ⟨ops, by rw [decodeCodeFuel_canonical _ hd, decodeCode_encodeCode], h⟩
    · rintro ⟨ops,hd,h⟩
      refine ⟨ops, ?_, h⟩
      rw [← encodeCode_decodeCode hd]
      exact decodeCodeFuel_encodeCode ops 21 (by rw [identify_shape h]; exact Nat.le_refl 21)
  · rename_i lim
    simp only [lift, guard, lim, ↓reduceIte]
    rfl

theorem scan_bound (bs : List Bool) : (scan bs).2 ≤ 21 := by
  unfold scan
  split
  · exact (parse_spec 21 bs).2.1
  · exact Nat.zero_le _

theorem walk_spec (c : Policy) (x : Int) (f : Nat) (ops : List Instr) (s : List Value) :
    (walk c x f ops s).1 = probe c x f ops s ∧
    (walk c x f ops s).2 ≤ ops.length ∧
    ∀ result, (walk c x f ops s).1 = some result → (walk c x f ops s).2 = ops.length := by
  induction ops generalizing f s with
  | nil => simp [walk]
  | cons i rest ih =>
    cases f with
    | zero => simp [walk, probe]
    | succ f =>
      rw [walk, probe]
      split
      · cases hs : step c.slots [.int x] i s with
        | error => simp
        | ok next =>
          obtain ⟨eq, le, exactLen⟩ := ih f next
          exact ⟨eq, Nat.succ_le_succ le, fun result h => congrArg Nat.succ (exactLen result h)⟩
      · simp

theorem offer_bound (c : Policy) (x : Int) (f : Nat) (p : Job) (r : Reply)
    (dst : List Instr) : (offer c x f p r dst).2 ≤ dst.length := by
  unfold offer
  repeat' split
  all_goals first | exact Nat.zero_le _ | exact (walk_spec c x p.2 dst []).2.1

private theorem offer_eq {dst : List Instr}
    (hc : recompile c.slots j.2 j.1 = some (encodeCode dst, j.2 - 11)) :
    (offer c x j.2 p r dst).1 = eligible c x j p r := by
  unfold offer eligible
  rw [hc]
  simp only [Option.some.injEq]
  repeat' split
  · rename_i hp
    have hd : decodeCode p.1 = some dst := by rw [← hp]; exact decodeCode_encodeCode _
    simp only [inspect, hd, Option.bind_some, (walk_spec ..).1]
  all_goals rfl

private theorem stage_eq {ops : List Instr} (hd : decodeCode j.1 = some ops)
    (snap : Receipt) : stage c x j snap = execute c x j.2 ops snap := by
  unfold stage
  rw [hd]
  rfl

theorem invoke_bound (c : Policy) (x : Int) (f : Nat) (p : Job) (old : Journal)
    (veto : Bool) (t a b : Int) :
    (invoke c x f p old veto t a b).2 ≤ 31 := by
  have le : (walk c x f (code t (.twin a b)) []).2 ≤ 21 := (walk_spec ..).2.1
  unfold invoke
  dsimp only
  split
  · exact Nat.le_trans le (by decide)
  · rename_i reply _
    exact Nat.add_le_add le (show (offer c x f p reply (code t (.single (a+b)))).2 ≤ 10
      from offer_bound ..)

private theorem invoke_eq (old : Journal) (veto : Bool)
    (auth : c.canRead ∧ c.canPublish ∧ 21 ≤ c.allowance ∧ 5 ≤ c.slots ∧ 21 ≤ j.2)
    (mag : x.natAbs ≤ c.magnitude) (hl : lift j.1 = some (t,a,b)) :
    (invoke c x j.2 p old veto t a b).1 = dispatch c x j p old veto := by
  have hd : decodeCode j.1 = some (code t (.twin a b)) := by
    rw [(Neural.bits_lift hl).1]; exact decodeCode_encodeCode _
  have hc : recompile c.slots j.2 j.1 =
      some (encodeCode (code t (.single (a+b))), j.2 - 11) := by
    simp only [recompile, guard, auth.2.2.2, and_self, ↓reduceIte, pure, bind, Option.bind, hl, bits]
  have href : reference c x j = (walk c x j.2 (code t (.twin a b)) []).1 := by
    rw [(walk_spec ..).1]
    simp only [reference, guard, auth, and_self, mag, ↓reduceIte, pure, bind, Option.bind, hl, inspect, hd]
  unfold invoke dispatch
  dsimp only
  rw [href]
  cases h : (walk c x j.2 (code t (.twin a b)) []).1 with
  | none => rfl
  | some reply =>
    simp only [bind, Option.bind_some, offer_eq hc, stage_eq hd]
    split
    · rename_i ok
      have hp : decodeCode p.1 = some (code t (.single (a+b))) := by
        unfold eligible at ok
        rw [hc] at ok
        repeat' split at ok
        all_goals try contradiction
        rename_i eq
        rw [← Option.some.inj eq]
        exact decodeCode_encodeCode _
      simp only [stage_eq hp]
    · rfl

/-- Exact receipt equality, including private execution cost and refusal. -/
theorem run_eq (c : Policy) (x : Int) (j p : Job) (old : Journal) (veto : Bool) :
    (Preflight.run c x j p old veto).1 = dispatch c x j p old veto := by
  unfold Preflight.run
  split
  · rename_i auth
    split
    · rename_i mag
      dsimp only
      rw [scan_eq]
      cases hl : lift j.1 with
      | none =>
        have h : reference c x j = none := by
          simp [reference, guard, auth, mag, hl]
        exact (refused h old veto).symm
      | some triple =>
        obtain ⟨t,a,b⟩ := triple
        exact invoke_eq old veto auth mag hl
    · rename_i mag
      have h : reference c x j = none := by simp [reference, guard, auth, mag]
      exact (refused h old veto).symm
  · rename_i auth
    have h : reference c x j = none := by
      simp only [reference, guard, auth, ↓reduceIte]
      rfl
    exact (refused h old veto).symm

theorem run_bound (c : Policy) (x : Int) (j p : Job) (old : Journal) (veto : Bool) :
    (Preflight.run c x j p old veto).2.1 ≤ 21 ∧ (Preflight.run c x j p old veto).2.2 ≤ 31 := by
  unfold Preflight.run
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨scan_bound _, invoke_bound ..⟩
    | exact ⟨scan_bound _, Nat.zero_le _⟩
    | exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Both ceilings can be reached together, even with a full retry. -/
theorem tight : ∃ (c : Policy) (x : Int) (j p : Job),
    Preflight.run c x j p [] true = (some ⟨[(0,0)],31⟩,21,31) := by
  refine ⟨⟨5,0,31,true,true,true,true,false⟩,0,
    (bits 0 (.twin 0 0),21),(bits 0 (.single 0),10),?_⟩
  rfl

theorem ceiling_iff (d s : Nat) :
    (∀ c x j p old veto,
      (Preflight.run c x j p old veto).2.1 ≤ d ∧
      (Preflight.run c x j p old veto).2.2 ≤ s) ↔ 21 ≤ d ∧ 31 ≤ s := by
  constructor
  · intro all
    obtain ⟨c,x,j,p,h⟩ := tight
    have le := all c x j p [] true
    rw [h] at le
    exact le
  · rintro ⟨hd,hs⟩ c x j p old veto
    obtain ⟨a,b⟩ := run_bound c x j p old veto
    exact ⟨Nat.le_trans a hd,Nat.le_trans b hs⟩

end AxiomProofs.Recompile.Hosted.Preflight
