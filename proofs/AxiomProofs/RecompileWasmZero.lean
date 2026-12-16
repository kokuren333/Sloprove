import AxiomLang.RecompileWasmZero

/-! Equality of the memory and termination tag of ordered data initialization.
The model observes neither segment identities nor the write trace. -/

open Recompile.Wasm Recompile.Wasm.Zero

namespace AxiomProofs.Recompile.Wasm.Zero

def Fresh (m : Memory) (z : Segment) : Prop :=
  ∀ i, z.offset ≤ i → i < z.stop → m i = 0

def Untouched (prior : List Segment) (z : Segment) : Prop :=
  ∀ s ∈ prior, ∀ i, z.offset ≤ i → i < z.stop → s.offset ≤ i → i < s.stop → False

private theorem write_eq {m : Memory} {z : Segment}
    (fresh : Fresh m z) (zeros : ∀ b ∈ z.bytes, b = 0) : z.write m = m := by
  funext i
  unfold Segment.write
  split
  · rename_i hi
    rw [fresh i hi.1 hi.2]
    exact zeros _ (List.getElem_mem _)
  · rfl

/-- The memory-only result tolerates even trapping predecessors and successors.
An earlier trap stops both runs before the proposed cut. -/
theorem elide {limit : Nat} {m : Memory} {prior : List Segment} {z : Segment}
    (later : List Segment) (bound : z.stop ≤ limit) (fresh : Fresh m z)
    (zeros : ∀ b ∈ z.bytes, b = 0) (free : Untouched prior z) :
    initMemory limit (prior ++ z :: later) m = initMemory limit (prior ++ later) m := by
  induction prior generalizing m with
  | nil => simp only [List.nil_append, initMemory, ite_eq_left bound, write_eq fresh zeros]
  | cons s rest ih =>
    simp only [List.cons_append, initMemory]
    split
    · apply ih
      · intro i lo hi
        have outside := free s (by simp) i lo hi
        unfold Segment.write
        split
        · rename_i hit
          exact (outside hit.1 hit.2).elim
        · exact fresh i lo hi
      · exact fun t ht => free t (List.mem_cons_of_mem _ ht)
    · rfl

/-- Observable exclusions are positive evidence requirements, independent
of memory equality. The checker also refuses out-of-bounds predecessors. -/
theorem check_iff (facts : Option Evidence) (limit : Nat) (m : Memory)
    (prior : List Segment) (z : Segment) :
    check facts limit m prior z = true ↔
      facts = some required ∧ z.stop ≤ limit ∧ (∀ s ∈ prior, s.stop ≤ limit) ∧
      Untouched prior z ∧ (∀ b ∈ z.bytes, b = 0) ∧ Fresh m z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.mem_range]
  unfold Untouched Fresh Segment.stop
  constructor
  · rintro ⟨⟨⟨⟨hf, hb⟩, hp⟩, hz⟩, hm⟩
    refine ⟨hf, hb, fun s hs => (hp s hs).1, ?_, hz, ?_⟩
    · intro s hs i lo hi left right
      have disjoint := (hp s hs).2
      omega
    · intro i lo hi
      simpa only [Nat.add_sub_of_le lo] using hm (i - z.offset) (by omega)
  · rintro ⟨hf, hb, hp, free, hz, hm⟩
    refine ⟨⟨⟨⟨hf, hb⟩, ?_⟩, hz⟩, fun j hj => hm (z.offset + j) (by omega) (by omega)⟩
    intro s hs
    refine ⟨hp s hs, ?_⟩
    apply Decidable.byContradiction
    intro h
    exact free s hs (max s.offset z.offset) (by omega) (by omega) (by omega) (by omega)

theorem check_sound {facts : Option Evidence} {limit : Nat} {m : Memory}
    {prior : List Segment} {z : Segment} (later : List Segment)
    (ok : check facts limit m prior z = true) :
    facts = some required ∧
    initMemory limit (prior ++ z :: later) m = initMemory limit (prior ++ later) m := by
  obtain ⟨hf, hb, _, free, hz, fresh⟩ := (check_iff ..).mp ok
  exact ⟨hf, elide later hb fresh hz free⟩

open Recompile.Wasm.Zero.Watris

/-- No assumptions about the contents of either retained payload. -/
theorem watris_iff {a b c : Bytes} (ha : a.length = 169) (hb : b.length = 56)
    (hc : c.length = 272) (facts : Option Evidence) (m : Memory) :
    check facts 65536 m (prior a b) (last c) = true ↔
      facts = some required ∧ (∀ v ∈ c, v = 0) ∧
      (∀ i, 6800 ≤ i → i < 7072 → m i = 0) := by
  rw [check_iff]
  simp only [prior, last, Fresh, Untouched, List.forall_mem_cons, Segment.stop, ha, hb, hc]
  constructor
  · rintro ⟨hf, _, _, _, hz, hm⟩
    exact ⟨hf, hz, hm⟩
  · rintro ⟨hf, hz, hm⟩
    exact ⟨hf, by decide, ⟨by decide, by decide, List.forall_mem_nil _⟩,
      ⟨by intros; omega, by intros; omega, List.forall_mem_nil _⟩, hz, hm⟩

theorem watris {a b : Bytes} {m : Memory} (ha : a.length = 169) (hb : b.length = 56)
    (fresh : ∀ i, 6800 ≤ i → i < 7072 → m i = 0) :
    initMemory 65536 (prior a b ++ [last (List.replicate 272 0)]) m =
      initMemory 65536 (prior a b) m := by
  have ok := (watris_iff ha hb (List.length_replicate (n := 272) (a := (0 : UInt8)))
    (some required) m).mpr ⟨rfl, fun _ hv => (List.mem_replicate.mp hv).2, fresh⟩
  simpa only [List.append_nil] using (check_sound [] ok).2

/-- Accepted bytes have the exact two frames and a common successful
memory outcome. Decoding the surrounding module is a separate obligation. -/
theorem propose_sound {facts : Option Evidence} {m : Memory} {input output : Bytes}
    (ok : propose facts m input = some output) :
    facts = some required ∧ input.length = 2987 ∧ output.length = 2708 ∧
    (∀ i, 6800 ≤ i → i < 7072 → m i = 0) ∧
    ∃ pre a b c post final,
      pre.length = 2391 ∧ a.length = 169 ∧ b.length = 56 ∧ c.length = 272 ∧
      post.length = 75 ∧ (∀ v ∈ c, v = 0) ∧
      input = source pre a b c post ∧ output = target pre a b post ∧
      initMemory 65536 (prior a b ++ [last c]) m = .done final ∧
      initMemory 65536 (prior a b) m = .done final := by
  unfold propose at ok
  split at ok
  · contradiction
  rename_i len
  simp only [bne_iff_ne, List.length_take] at len
  have hin : input.length = 2987 := by omega
  let pre := input.take 2391
  let a := (input.drop 2402).take 169
  let b := (input.drop 2577).take 56
  let c := (input.drop 2640).take 272
  let post := input.drop 2912
  have hp : pre.length = 2391 := by simp [pre, hin]
  have ha : a.length = 169 := by simp [a, hin]
  have hb : b.length = 56 := by simp [b, hin]
  have hc : c.length = 272 := by simp [c, hin]
  have ht : post.length = 75 := by simp [post, hin]
  change (if input == source pre a b c post && check facts 65536 m (prior a b) (last c)
    then some (target pre a b post) else none) = some output at ok
  split at ok
  · rename_i guard
    simp only [Bool.and_eq_true, beq_iff_eq] at guard
    obtain ⟨hf, hz, hm⟩ := (watris_iff ha hb hc facts m).mp guard.2
    have hout := (Option.some.inj ok).symm
    have same := (check_sound [] guard.2).2
    rw [List.append_nil] at same
    have done : initMemory 65536 (prior a b) m =
        .done (Segment.write ⟨6736, b⟩ (Segment.write ⟨6560, a⟩ m)) := by
      simp [prior, initMemory, Segment.stop, ha, hb]
    refine ⟨hf, hin, ?_, hm, pre, a, b, c, post, _, hp, ha, hb, hc, ht, hz,
      guard.1, hout, same.trans done, done⟩
    · rw [hout]
      simp [target, retained, hp, ha, hb, ht]
  · contradiction

end AxiomProofs.Recompile.Wasm.Zero
