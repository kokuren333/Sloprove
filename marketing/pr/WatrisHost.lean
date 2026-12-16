import Init

/-! Fixed Watris initialization only. Each destination must fit one page.
    The two retained payloads are shared and otherwise unconstrained. -/

namespace Marketing.WatrisHost

abbrev Address := Fin 65536
abbrev Page := Address → UInt8
abbrev Payload (length : Nat) := Fin length → UInt8

def write {n : Nat} (before : Page) (start : Nat) (data : Payload n)
    (_fits : start + n ≤ 65536) : Page := fun i =>
  if h : start ≤ i.val ∧ i.val < start + n then
    data ⟨i.val - start, by omega⟩
  else before i

variable (host : Page) (a : Payload 169) (b : Payload 56)

def pilot : Page :=
  write (write host 6560 a (by decide)) 6736 b (by decide)

def original : Page :=
  write (pilot host a b) 6800 (n := 272) (fun _ => 0) (by decide)

/-- Every difference is an initially nonzero byte in the omitted interval,
    and every such byte differs, even when several are nonzero together. -/
theorem differs_iff (i : Address) :
    original host a b i ≠ pilot host a b i ↔
      (6800 ≤ i.val ∧ i.val < 7072) ∧ host i ≠ 0 := by
  by_cases cut : 6800 ≤ i.val ∧ i.val < 7072
  · have afterFirst : ¬ (6560 ≤ i.val ∧ i.val < 6560 + 169) := by omega
    have afterSecond : ¬ (6736 ≤ i.val ∧ i.val < 6736 + 56) := by omega
    simp [original, pilot, write, cut, afterFirst, afterSecond, eq_comm]
  · simp [original, write, cut]

theorem equal_iff :
    original host a b = pilot host a b ↔
      ∀ i : Address, 6800 ≤ i.val → i.val < 7072 → host i = 0 := by
  constructor
  · intro same i lo hi
    apply Decidable.byContradiction
    intro dirty
    exact (differs_iff host a b i).mpr ⟨⟨lo, hi⟩, dirty⟩ (congrFun same i)
  · intro zero
    funext i
    apply Decidable.byContradiction
    intro different
    obtain ⟨⟨lo, hi⟩, dirty⟩ := (differs_iff host a b i).mp different
    exact dirty (zero i lo hi)

#print axioms differs_iff
#print axioms equal_iff

end Marketing.WatrisHost
