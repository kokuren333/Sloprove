import Std

namespace DmgCaptureOrder

-- A fixed number of records is required even if two screens are identical.
def aligned (count : Nat) (ids : List Nat) : Prop :=
  ids.length = count ∧ ∀ i : Fin ids.length, ids.get i = i.val

theorem uniqueTrace (count : Nat) (ids : List Nat) :
    aligned count ids ↔ ids = List.range count := by
  constructor
  · rintro ⟨hlen, h⟩
    apply List.ext_get
    · simpa using hlen
    · intro i hi hj
      simpa using h ⟨i, hi⟩
  · rintro rfl
    simp [aligned]

theorem distinctRecords {count : Nat} {ids : List Nat} (h : aligned count ids)
    (i j : Fin ids.length) (he : ids.get i = ids.get j) : i = j := by
  apply Fin.ext
  simpa only [h.2 i, h.2 j] using he

-- Within a four-T read slot, first and last samples may disagree.
def sample (before after edge t : Nat) := if edge ≤ t then after else before

theorem phaseDifference (a b edge t : Nat) :
    sample a b edge t ≠ sample a b edge (t + 3) ↔
      a ≠ b ∧ t < edge ∧ edge ≤ t + 3 := by
  unfold sample
  split <;> split <;> omega

example : sample 237 238 81 80 = 237 ∧ sample 237 238 81 83 = 238 := by decide

#print axioms uniqueTrace
#print axioms distinctRecords
#print axioms phaseDifference
end DmgCaptureOrder
