import AxiomLang.RecompileWasmMeter
import AxiomProofs.RecompileWasmSelect

/-! # Agreement and magnitude-test bounds for hosted Wasm selection -/

open AxiomVM Recompile Recompile.Wasm Recompile.Wasm.Wide Recompile.Wasm.Wide.Meter

namespace AxiomProofs.Recompile.Wasm.Wide.Meter

/-- Both permitted steps produce exactly one integer above an unchanged
suffix of the previously checked stack. -/
theorem top_range {s next : List Value} {limit m : Nat} {i : Instr}
    (ok : inRange limit s = true) (op : sumOp i = true)
    (h : step m [] i s = .ok next) :
    topOK limit next = inRange limit next := by
  cases i <;> try contradiction
  case pushInt =>
    rw [step] at h
    split at h
    · cases h
      simp [topOK, inRange] at ok ⊢
      exact fun _ => ok
    · contradiction
  case add =>
    unfold step at h
    split at h <;> try contradiction
    cases h
    simp [inRange] at ok
    simp [topOK, inRange]
    exact fun _ => ok.2.2

private theorem refused {c : Contract} {s : List Value} (fuel : Nat) (code : List Instr)
    (bad : inRange c.maxAbs s ≠ true) : replay c fuel code s = none := by
  cases h : replay c fuel code s with
  | none => rfl
  | some r =>
    obtain ⟨v,k⟩ := r
    obtain ⟨_, _, he, ok⟩ := (replay_sound [] h).2.2.2 0
    simp [exec_nil] at he
    exact (bad (he.1.symm ▸ ok)).elim

theorem loop_eq (c : Contract) (fuel : Nat) (code : List Instr) (s : DStack)
    (wf : s.WF) (ok : inRange c.maxAbs s.vals = true) :
    (loop c fuel code s).1 = replay c fuel code s.vals := by
  induction code generalizing fuel s with
  | nil =>
    rw [loop]
    split
    · rename_i v hv
      rw [hv] at ok
      simp [inRange] at ok
      simp [replay, hv, ok]
    · rw [replay]
      all_goals simp <;> assumption
  | cons i rest ih =>
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [loop, replay, ok, Bool.and_true]
      by_cases op : sumOp i = true
      · simp only [op, ↓reduceIte]
        obtain ⟨agree, preserve⟩ := stepD_agree (maxStack := c.maxStack)
          (env := []) (i := i) wf
        rw [← agree]
        cases hd : stepD c.maxStack [] i s with
        | error => rfl
        | ok next =>
          rw [hd] at agree
          have ht := top_range ok op (show step c.maxStack [] i s.vals = .ok next.vals
            from agree.symm)
          simp only [Except.map, ht]
          split
          · exact ih f next (preserve next hd) (by assumption)
          · exact (refused f rest (by assumption)).symm
      · simp [op]

/-- Failed steps consume no magnitude test. A failing test still counts. -/
theorem loop_cost (c : Contract) (fuel : Nat) (code : List Instr) (s : DStack) :
    (loop c fuel code s).2 ≤ min fuel code.length ∧
    ((loop c fuel code s).1 ≠ none → (loop c fuel code s).2 = code.length) := by
  induction code generalizing fuel s with
  | nil => rw [loop]; split <;> simp
  | cons i rest ih =>
    cases fuel with
    | zero => simp [loop]
    | succ f =>
      rw [loop]
      split
      · split
        · simp
        · rename_i next _
          split
          · obtain ⟨le, eq⟩ := ih f next
            simp only [List.length_cons, Nat.add_right_cancel_iff]
            exact ⟨by omega, eq⟩
          · simp
      · simp

theorem inspect_eq (c : Contract) (p : Request) : (inspect c p).1 = monitor c p := by
  unfold inspect monitor
  cases Wide.lift p.1 with
  | none => rfl
  | some t => exact loop_eq c p.2 t.lower _ (DStack.ofList_wf []) rfl

theorem choose_eq (c : Contract) (ref candidate : Request) :
    (choose c ref candidate).1 = Wide.select c ref candidate := by
  unfold choose Wide.select accepts
  rw [← inspect_eq c ref, ← inspect_eq c candidate]
  split
  · obtain ⟨r, cost⟩ := inspect c ref
    cases r <;> rfl
  · rfl

private theorem density (t : IntSum) :
    3 * t.adds + 2 ≤ (body t).length := by
  induction t with
  | lit v => rw [body, constant, IntSum.adds]; split <;> simp
  | add l r hl hr =>
    simp only [IntSum.adds, body, List.length_append, List.length_cons, List.length_nil]
    omega

/-- A two-byte constant per leaf and one byte per add. A wide standalone
literal also meets both bounds. No successful replay premise is needed. -/
theorem lift_cost {b : Bytes} {t : IntSum} (h : Wide.lift b = some t) :
    t.lower.length ≤ 81 ∧ (b.length ≤ 36 → t.lower.length = 1) := by
  unfold Wide.lift at h
  cases ho : Wasm.lift b with
  | some u =>
    rw [ho] at h
    cases h
    have he := emit_lift ho
    simp [emit] at he
    rw [← he.2, frame_length, lower_length]
    have := density t
    omega
  | none =>
    rw [ho] at h
    cases hw : readWide b with
    | none => rw [hw] at h; contradiction
    | some v =>
      rw [hw] at h
      cases h
      simp [IntSum.lower]

theorem inspect_bound (c : Contract) (p : Request) :
    (inspect c p).2 ≤ min p.2 81 ∧ (p.1.length ≤ 36 → (inspect c p).2 ≤ 1) := by
  unfold inspect
  split
  · simp
  · rename_i t ht
    obtain ⟨le, short⟩ := lift_cost ht
    have := (loop_cost c p.2 t.lower (DStack.ofList [])).1
    omega

theorem inspect_exact {c : Contract} {p : Request} {t : IntSum}
    (h : Wide.lift p.1 = some t) (ok : monitor c p ≠ none) :
    (inspect c p).2 = 2 * t.adds + 1 := by
  rw [← inspect_eq] at ok
  unfold inspect at ok ⊢
  rw [h] at ok ⊢
  exact ((loop_cost c p.2 t.lower (DStack.ofList [])).2 ok).trans (lower_length t)

theorem choose_bound (c : Contract) (ref candidate : Request) :
    (choose c ref candidate).2 ≤ 82 := by
  have hr := (inspect_bound c ref).1
  unfold choose
  split
  · rename_i hg
    simp at hg
    have cap : candidate.1.length ≤ 36 := by omega
    have hc := (inspect_bound c candidate).2 cap
    generalize inspect c ref = a at *
    generalize inspect c candidate = b at *
    obtain ⟨r, cost⟩ := a
    cases r <;> simp only <;> omega
  · exact Nat.zero_le _

private def zeros : Nat → IntSum
  | 0 => .lit 0
  | n + 1 => .add (zeros n) (.lit 0)

private theorem zeros_length (n : Nat) : (body (zeros n)).length = 3 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeros, body, List.length_append, List.length_append, ih]
    change 3 * n + 2 + 2 + 1 = _
    omega

private theorem zeros_replay (n f : Nat) (tail : List Instr) :
    let c : Contract := ⟨2, 0, true, false⟩
    replay c (2 * n + 1 + f) ((zeros n).lower ++ tail) [] =
      replay c f tail [.int 0] := by
  dsimp only
  induction n generalizing f tail with
  | zero =>
    rw [show 2 * 0 + 1 + f = f + 1 by omega]
    rfl
  | succ n ih =>
    rw [zeros, IntSum.lower, List.append_assoc, List.append_assoc,
      show 2 * (n + 1) + 1 + f = 2 * n + 1 + (f + 2) by omega, ih]
    rfl

private theorem inspect_success {c : Contract} {p : Request} {t : IntSum} {v : Int} {k : Nat}
    (hl : Wide.lift p.1 = some t) (h : replay c p.2 t.lower [] = some (v, k)) :
    inspect c p = (some (v, k), 2 * t.adds + 1) := by
  have hm : monitor c p = some (v, k) := by simp [monitor, hl, h]
  exact Prod.ext ((inspect_eq c p).trans hm)
    (inspect_exact (c := c) (p := p) hl (by simp [hm]))

private theorem inspect_zeros (n : Nat) (b : Bytes) (h : Wide.lift b = some (zeros n)) :
    inspect ⟨2, 0, true, false⟩ (b, 2 * n + 1) = (some (0, 0), 2 * (zeros n).adds + 1) := by
  apply inspect_success h
  have hr := zeros_replay n 0 []
  rw [List.append_nil] at hr
  exact hr

/-- A left spine of 41 zeros attains the bound, with an accepted proposal. -/
theorem choose_tight : ∃ (c : Contract) (ref candidate : Request),
    choose c ref candidate = (candidate, 82) := by
  let c : Contract := ⟨2, 0, true, false⟩
  let t := zeros 40
  let ref : Request := (frame (body t), 81)
  let candidate : Request := (frame [65, 0], 1)
  have len : (body t).length = 122 := zeros_length 40
  have he : emit t = some ref.1 := by
    have fit : fits t = true := by unfold t; decide
    simp [emit, fit, len, ref]
  have hl : Wide.lift ref.1 = some t := by simp [Wide.lift, lift_emit he]
  have hr : inspect c ref = (some (0, 0), 81) := by
    have ha : (zeros 40).adds = 40 := by decide
    have h := inspect_zeros 40 ref.1 hl
    rw [ha] at h
    exact h
  have hc : inspect c candidate = (some (0, 0), 1) := by unfold c candidate; decide
  have shorter : candidate.1.length < ref.1.length := by
    change 34 < (frame (body t)).length
    rw [frame_length, len]
    decide
  refine ⟨c, ref, candidate, ?_⟩
  unfold choose
  rw [hr, hc]
  simp only [shorter, decide_true]
  rfl

end AxiomProofs.Recompile.Wasm.Wide.Meter
