import AxiomLang.RecompileNES

open Recompile.NES

namespace AxiomProofs.Recompile.NES

theorem admission_iff (p c n : Nat) :
    (admitLayout p c n).isSome = true ↔ Supported p c n := by
  simp [admitLayout, Segment.stop, Supported]
  split
  · by_cases he : 16 + 16384 * p + 8192 * c = n <;> simp [he] <;> omega
  simp
  omega

theorem layout_iff (p c n : Nat) (l : Layout) :
    admitLayout p c n = some l ↔ Supported p c n ∧ Exact p c n l := by
  constructor
  · intro h
    refine ⟨(admission_iff p c n).mp (by simp [h]), ?_⟩
    unfold admitLayout at h
    split at h
    · dsimp only at h
      split at h
      · cases h
        exact ⟨rfl, rfl, rfl, rfl, by assumption⟩
      · contradiction
    · contradiction
  · rintro ⟨⟨hp, hc, rfl⟩, he⟩
    rcases l with ⟨⟨a,b⟩,⟨d,e⟩⟩
    simp only [Exact, Segment.stop] at he
    rcases he with ⟨rfl,rfl,rfl,rfl,_⟩
    simp [admitLayout, Segment.stop, show 1 ≤ p ∧ p ≤ 2 ∧ c ≤ 1 by omega]

theorem segments {p c n : Nat} {l : Layout} (h : admitLayout p c n = some l) :
    16400 ≤ n ∧ n ≤ 40976 ∧ l.prg.offset < l.prg.stop ∧
    l.prg.stop = l.chr.offset ∧ l.chr.offset ≤ l.chr.stop ∧ l.chr.stop = n ∧
    (l.chr.length = 0 ↔ c = 0) ∧ (l.chr.offset = n ↔ c = 0) := by
  have facts := (layout_iff p c n l).mp h
  unfold Supported Exact Segment.stop at facts
  unfold Segment.stop
  omega

theorem inspect_iff (n : Nat) (b : Bytes) (l : Layout) :
    inspect n b = some l ↔ HeaderOK b ∧
      Supported (b 4).toNat (b 5).toNat n ∧ Exact (b 4).toNat (b 5).toNat n l := by
  have zeros : (List.range 9).all (fun j => b (7 + j) == 0) = true ↔
      ∀ i, 7 ≤ i → i < 16 → b i = 0 := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h i lo hi
      rw [show i = 7 + (i - 7) by omega]
      exact h _ (by omega)
    · intro h j hj
      exact h _ (by omega) (by omega)
  by_cases short : n < 16
  · have bad : ¬ Supported (b 4).toNat (b 5).toNat n := by unfold Supported; omega
    simp [inspect, short, bad]
  · simp [inspect, short, zeros, HeaderOK, layout_iff]

/-- Extraction never clips an accepted range. Retaining the header and these
two slices suffices to reconstruct the original image, including empty CHR. -/
theorem slices {data : ByteArray} {l : Layout} (h : inspectBytes data = some l) :
    let prg := data.extract l.prg.offset l.prg.stop
    let chr := data.extract l.chr.offset l.chr.stop
    prg.size = l.prg.length ∧ chr.size = l.chr.length ∧
      data.extract 0 16 ++ prg ++ chr = data := by
  unfold inspectBytes at h
  obtain ⟨_, _, start, _, adjacent, _, eof⟩ := (inspect_iff _ _ _).mp h
  have bounds : l.prg.stop ≤ data.size := by
    rw [← eof, ← adjacent]
    exact Nat.le_add_right _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [ByteArray.size_extract, Nat.min_eq_left bounds, Segment.stop, Nat.add_sub_cancel_left]
  · rw [ByteArray.size_extract, Nat.min_eq_left (Nat.le_of_eq eof), Segment.stop,
      Nat.add_sub_cancel_left]
  · have ordered : 16 ≤ l.prg.stop := by rw [Segment.stop, start]; omega
    rw [start, adjacent, eof, ByteArray.extract_append_extract, Nat.zero_min,
      Nat.max_eq_right ordered, ByteArray.extract_append_extract, Nat.zero_min,
      Nat.max_eq_right bounds, ByteArray.extract_zero_size]

/-- Known size, arbitrary payload. A certificate fixes enough in-file bytes
to force the exact same answer for every completion. Repeats count again. -/
def Certificate (n : Nat) (b : Bytes) (xs : List Nat) : Prop :=
  (∀ i ∈ xs, i < n) ∧
    ∀ other : Bytes, (∀ i ∈ xs, other i = b i) → inspect n other = inspect n b

theorem header_suffices (n : Nat) (b : Bytes) :
    Certificate n b (List.range (min n 16)) := by
  constructor
  · simp only [List.mem_range]
    intros
    omega
  intro other same
  by_cases short : n < 16
  · simp [inspect, short]
  rw [Nat.min_eq_right (by omega : 16 ≤ n)] at same
  simp only [List.mem_range] at same
  have tail : (∀ i, 7 ≤ i → i < 16 → other i = 0) ↔
      (∀ i, 7 ≤ i → i < 16 → b i = 0) := by
    constructor <;> intro h i lo hi <;> specialize h i lo hi <;>
      simp_all only [same i hi]
  apply Option.ext
  intro l
  rw [inspect_iff, inspect_iff]
  simp only [HeaderOK, tail, same 0 (by decide), same 1 (by decide), same 2 (by decide),
    same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide)]

private theorem no_ff {n : Nat} {b : Bytes} {l : Layout} (h : inspect n b = some l)
    (i : Nat) (hi : i < 16) : b i ≠ 255 := by
  obtain ⟨⟨h0,h1,h2,h3,h6,hz⟩,⟨hp,hc,_⟩,_⟩ := (inspect_iff n b l).mp h
  by_cases late : 7 ≤ i
  · rw [hz i late hi]
    decide
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  intro bad
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem minimum {n : Nat} {b : Bytes} {l : Layout} {xs : List Nat}
    (h : inspect n b = some l) (cert : Certificate n b xs) :
    List.range 16 ⊆ xs ∧ 16 ≤ xs.length := by
  have required : List.range 16 ⊆ xs := by
    intro i hi
    apply Decidable.byContradiction
    intro missing
    let other : Bytes := fun j => if j = i then 255 else b j
    have same : inspect n other = some l := by
      rw [← h]
      apply cert.2
      intro j hj
      have ne : j ≠ i := by intro eq; exact missing (eq ▸ hj)
      simp [other, ne]
    exact no_ff same i (List.mem_range.mp hi) (by simp [other])
  exact ⟨required, by simpa using List.nodup_range.length_le_of_subset required⟩

end AxiomProofs.Recompile.NES
