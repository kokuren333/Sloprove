import AxiomLang.RecompileWasmFrame
import AxiomProofs.RecompileWasmZero

/-! A byte grammar for complete section slices and the two Watris files.
No instruction, import or data expression semantics are assumed by the grammar. -/

open Recompile.Wasm Recompile.Wasm.Frame Recompile.Wasm.Zero Recompile.Wasm.Zero.Watris

namespace AxiomProofs.Recompile.Wasm.Frame

/-- One or two unsigned base-128 digits, low digit first. -/
inductive Size : Bytes → Nat → Prop where
  | short (x : UInt8) (lo : x.toNat < 128) : Size [x] x.toNat
  | long (x y : UInt8) (cont : 128 ≤ x.toNat) (hi : 0 < y.toNat ∧ y.toNat < 128) :
      Size [x,y] (x.toNat - 128 + 128 * y.toNat)

/-- Exact exhaustion, with a trace of section IDs in file order. -/
inductive Slice : UInt8 → Bytes → Bytes → Prop where
  | empty (prev) : Slice prev [] []
  | step {prev k : UInt8} {digits payload rest ids : Bytes}
      (size : Size digits payload.length)
      (allowed : (k = 0 ∧ ∃ tail, payload = featureName ++ tail) ∨
        (prev < k ∧ k ∈ ([1,2,3,5,6,7,8,10] : Bytes)))
      (more : Slice (if k = 0 then prev else k) rest ids) :
      Slice prev (k :: (digits ++ (payload ++ rest))) (k :: ids)

theorem size_sound {xs rest : Bytes} {n : Nat} (ok : size? xs = some (n, rest)) :
    ∃ digits, Size digits n ∧ xs = digits ++ rest := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [size?.eq_def] at ok
    dsimp only at ok
    split at ok
    · rename_i lo
      cases ok
      exact ⟨_, .short x lo, rfl⟩
    · rename_i cont
      cases xs with
      | nil => contradiction
      | cons y ys =>
        dsimp only at ok
        split at ok
        · rename_i hi
          cases ok
          exact ⟨_, .long x y (Nat.le_of_not_gt cont) hi, rfl⟩
        · contradiction

theorem walk_sound {fuel left : Nat} {prev : UInt8} {xs : Bytes}
    (ok : walk fuel prev xs = some left) :
    ∃ ids, Slice prev xs ids ∧ ids.length + left = fuel := by
  induction fuel generalizing prev xs with
  | zero =>
    cases xs with
    | nil => cases ok; exact ⟨_, .empty prev, rfl⟩
    | cons => contradiction
  | succ fuel ih =>
    cases xs with
    | nil => cases ok; exact ⟨_, .empty prev, by simp⟩
    | cons k xs =>
      rw [walk] at ok
      split at ok
      · contradiction
      · rename_i n body parsed
        dsimp only at ok
        split at ok
        · rename_i guard
          obtain ⟨ids, more, used⟩ := ih ok
          obtain ⟨digits, size, hx⟩ := size_sound parsed
          have enc : Size digits (body.take n).length := by rw [guard.1]; exact size
          have splitBody : xs = digits ++ (body.take n ++ body.drop n) := by
            rw [List.take_append_drop, hx]
          rw [splitBody]
          refine ⟨_, .step enc ?_ more, by simp only [List.length_cons]; omega⟩
          rcases guard.2 with ⟨hk, name⟩ | standard
          · exact Or.inl ⟨hk, (body.take n).drop featureName.length, by
              conv => rhs; lhs; rw [← name]
              rw [List.take_append_drop]⟩
          · exact Or.inr standard
        · contradiction

theorem excluded {prev : UInt8} {xs ids : Bytes} (s : Slice prev xs ids) :
    11 ∉ ids ∧ 12 ∉ ids := by
  induction s with
  | empty => simp
  | @step prev k digits payload rest ids size allowed more ih =>
    have hk : k ∈ ([0,1,2,3,5,6,7,8,10] : Bytes) :=
      List.mem_cons.mpr (allowed.imp And.left And.right)
    have h11 : (11 : UInt8) ≠ k := by rintro rfl; revert hk; decide
    have h12 : (12 : UInt8) ≠ k := by rintro rfl; revert hk; decide
    simp [h11, h12, ih.1, ih.2]

def Envelope (pre post : Bytes) : Prop :=
  ∃ body before after_,
    pre = preamble ++ body ∧ Slice 0 body before ∧ Slice 11 post after_ ∧
    (before ++ 11 :: after_).length ≤ 32 ∧
    (before ++ 11 :: after_).count 11 = 1 ∧ 12 ∉ (before ++ 11 :: after_)

theorem surrounds_sound {pre post : Bytes} (ok : surrounds pre post = true) :
    Envelope pre post := by
  simp only [surrounds, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨header, ok⟩ := ok
  split at ok
  · contradiction
  rename_i remaining first
  obtain ⟨left, second⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨before, hs, ns⟩ := walk_sound first
  obtain ⟨after_, ht, nt⟩ := walk_sound second
  obtain ⟨h11, h12⟩ := excluded hs
  obtain ⟨t11, t12⟩ := excluded ht
  refine ⟨_, before, after_, ?_, hs, ht, ?_, ?_, ?_⟩
  · rw [← header, List.take_append_drop]
  · simp only [List.length_append, List.length_cons]; omega
  · simp [List.count_eq_zero_of_not_mem h11, List.count_eq_zero_of_not_mem t11]
  · simp [h12, t12]

/-- A single data section at the specified half-open file interval. -/
def DataAt (file pre payload post : Bytes) (stop : Nat) : Prop :=
  ∃ digits, Size digits payload.length ∧
    pre.length = 2391 ∧ pre.length + 1 + digits.length + payload.length = stop ∧
    file = pre ++ (11 :: (digits ++ payload)) ++ post

def originalData (a b c : Bytes) : Bytes :=
  [3] ++ retained a b ++ [0,65,144,53,11,144,2] ++ c

def pilotData (a b : Bytes) : Bytes := [2] ++ retained a b

/-- The same section slices enclose both data vectors. Only the fixed
active-write model is interpreted. Evidence and the snapshot are inputs. -/
theorem verify_sound {facts : Option Evidence} {m : Memory} {input output : Bytes}
    (ok : verify facts m input output = true) :
    facts = some required ∧ input.length = 2987 ∧ output.length = 2708 ∧
    (∀ i, 6800 ≤ i → i < 7072 → m i = 0) ∧
    ∃ pre a b c post final,
      Envelope pre post ∧ post.length = 75 ∧
      a.length = 169 ∧ b.length = 56 ∧ c.length = 272 ∧ (∀ v ∈ c, v = 0) ∧
      DataAt input pre (originalData a b c) post 2912 ∧
      DataAt output pre (pilotData a b) post 2633 ∧
      initMemory 65536 (prior a b ++ [last c]) m = .done final ∧
      initMemory 65536 (prior a b) m = .done final := by
  unfold verify at ok
  split at ok
  · contradiction
  rename_i candidate accepted
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨rfl, outer⟩ := ok
  obtain ⟨hf, hin, hout, fresh, pre, a, b, c, post, final, hp, ha, hb, hc, ht,
    zeros, src, dst, run₁, run₂⟩ := Zero.propose_sound accepted
  have len₁ : (originalData a b c).length = 518 := by
    simp [originalData, retained, ha, hb, hc]
  have len₂ : (pilotData a b).length = 239 := by
    simp [pilotData, retained, ha, hb]
  have file₁ : input = pre ++ (11 :: ([134,4] ++ originalData a b c)) ++ post := by
    rw [src]
    simp [source, originalData, List.append_assoc]
  have file₂ : candidate = pre ++ (11 :: ([239,1] ++ pilotData a b)) ++ post := by
    rw [dst]
    simp [target, pilotData, List.append_assoc]
  have cut : (pre ++ (11 :: ([134,4] ++ originalData a b c))).length = 2912 := by
    simp [hp, len₁]
  have first : input.take 2391 = pre := by
    rw [file₁, List.append_assoc, List.take_left' hp]
  have lastBytes : input.drop 2912 = post := by rw [file₁, List.drop_left' cut]
  rw [first, lastBytes] at outer
  refine ⟨hf, hin, hout, fresh, pre, a, b, c, post, final, surrounds_sound outer,
    ht, ha, hb, hc, zeros, ⟨[134,4], ?_, hp, ?_, file₁⟩,
    ⟨[239,1], ?_, hp, ?_, file₂⟩, run₁, run₂⟩
  · rw [len₁]
    exact .long 134 4 (by decide) (by decide)
  · rw [hp, len₁]; rfl
  · rw [len₂]
    exact .long 239 1 (by decide) (by decide)
  · rw [hp, len₂]; rfl

end AxiomProofs.Recompile.Wasm.Frame
