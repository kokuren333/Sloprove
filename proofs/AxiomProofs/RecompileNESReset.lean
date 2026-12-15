import AxiomLang.RecompileNESReset
import AxiomProofs.RecompileNES

open Recompile.NES

namespace AxiomProofs.Recompile.NES

theorem prg_bounds {l : Layout} {a i : Nat} (h : prgOffset l a = some i) :
    l.prg.offset ≤ i ∧ i < l.prg.stop := by
  unfold prgOffset at h
  split at h
  · rename_i ok
    have eq := Option.some.inj h
    have := Nat.mod_lt (a - 0x8000) (show 0 < l.prg.length by omega)
    unfold Segment.stop
    omega
  contradiction

private theorem geometry {n : Nat} {b : Bytes} {l : Layout} (h : inspect n b = some l) :
    l.prg.offset = 16 ∧ (l.prg.length = 16384 ∨ l.prg.length = 32768) ∧ l.prg.stop ≤ n := by
  obtain ⟨_, hs, he⟩ := (inspect_iff _ _ _).mp h
  unfold Supported at hs
  unfold Exact Segment.stop at he
  unfold Segment.stop
  omega

theorem windows {n : Nat} {b : Bytes} {l : Layout} (h : inspect n b = some l) (a : Nat) :
    prgOffset l a = if 0x8000 ≤ a ∧ a < 0x10000 then some (windowOffset l a) else none := by
  obtain ⟨start, len, _⟩ := geometry h
  simp only [prgOffset, start, len, true_and]
  split
  · apply congrArg some
    unfold windowOffset
    rcases len with hlen|hlen <;> simp [hlen] <;> split <;> omega
  rfl

theorem mirrored {n : Nat} {b : Bytes} {l : Layout} (h : inspect n b = some l)
    (one : l.prg.length = 16384) {a : Nat} (lo : 0x8000 ≤ a) (hi : a < 0xc000) :
    prgOffset l (a + 16384) = prgOffset l a := by
  rw [windows h, windows h]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  apply congrArg some
  simp [windowOffset, one, hi, show ¬ a + 16384 < 0xc000 by omega]

theorem linear {n : Nat} {b : Bytes} {l : Layout} (h : inspect n b = some l)
    (two : l.prg.length = 32768) {a : Nat} (lo : 0x8000 ≤ a) (hi : a < 0x10000) :
    prgOffset l a = some (16 + (a - 0x8000)) := by
  rw [windows h, ite_eq_left ⟨lo,hi⟩]
  apply congrArg some
  simp [windowOffset, two]
  omega

theorem vector_offsets {n : Nat} {b : Bytes} {l : Layout} (h : inspect n b = some l) :
    prgOffset l 0xfffc = some (l.prg.stop - 4) ∧
    prgOffset l 0xfffd = some (l.prg.stop - 3) ∧
    16 ≤ l.prg.stop - 4 ∧ l.prg.stop - 3 < n := by
  obtain ⟨start, len, endLe⟩ := geometry h
  rw [windows h, windows h]
  unfold Segment.stop at *
  rcases len with hl|hl <;> simp [windowOffset, start, hl] <;> omega

theorem reset_iff (n : Nat) (b : Bytes) (e : Entry) :
    reset n b = some e ↔ ∃ l, inspect n b = some l ∧ ResetSpec b l e := by
  cases h : inspect n b with
  | none => simp [reset, h]
  | some l =>
    obtain ⟨lo,hi,_⟩ := vector_offsets h
    rcases e with ⟨pc,i⟩
    simp only [reset, h, Option.bind_eq_bind, Option.bind_some, lo, hi]
    rw [windows h]
    split <;> simp [ResetSpec] <;> grind

theorem resetEntry_iff (data : ByteArray) (e : Entry) :
    resetEntry data = some e ↔ ∃ l lo hi, inspectBytes data = some l ∧
      data[l.prg.stop - 4]? = some lo ∧ data[l.prg.stop - 3]? = some hi ∧
      e.pc = lo.toNat + 256 * hi.toNat ∧ 0x8000 ≤ e.pc ∧ e.pc < 0x10000 ∧
      e.offset = windowOffset l e.pc ∧ 16 ≤ e.offset ∧ e.offset < l.prg.stop ∧
      l.prg.stop ≤ data.size := by
  unfold resetEntry inspectBytes
  rw [reset_iff]
  constructor
  · rintro ⟨l, h, spec⟩
    obtain ⟨start, _, bound⟩ := geometry h
    obtain ⟨_, _, _, hi⟩ := vector_offsets h
    have lo : l.prg.stop - 4 < data.size := by omega
    obtain ⟨pc, low, high, eq⟩ := spec
    have ok : prgOffset l e.pc = some e.offset := by
      rw [windows h, ite_eq_left ⟨low,high⟩, eq]
    have inside := prg_bounds ok
    dsimp only at pc
    rw [getElem?_pos data _ lo, getElem?_pos data _ hi] at pc
    exact ⟨l, _, _, h, getElem?_pos data _ lo, getElem?_pos data _ hi, pc, low, high, eq,
      start ▸ inside.1, inside.2, bound⟩
  · rintro ⟨l, lo, hi, h, hlo, hhi, pc, low, high, eq, _⟩
    refine ⟨l, h, ?_, low, high, eq⟩
    simp [hlo, hhi, pc]

theorem reset_accepts (data : ByteArray) :
    (resetEntry data).isSome = true ↔ ∃ l lo hi, inspectBytes data = some l ∧
      data[l.prg.stop - 4]? = some lo ∧ data[l.prg.stop - 3]? = some hi ∧
      0x8000 ≤ lo.toNat + 256 * hi.toNat ∧ lo.toNat + 256 * hi.toNat < 0x10000 := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨l,lo,hi,hdr,a,c,pc,low,high,_⟩ := (resetEntry_iff _ _).mp h
    exact ⟨l,lo,hi,hdr,a,c,pc ▸ low,pc ▸ high⟩
  · rintro ⟨l,lo,hi,hdr,a,c,low,high⟩
    let pc := lo.toNat + 256 * hi.toNat
    refine ⟨⟨pc,windowOffset l pc⟩, ?_⟩
    unfold resetEntry
    apply (reset_iff _ _ _).mpr
    refine ⟨l, hdr, ?_, low, high, rfl⟩
    simp [pc, a, c]

/-- Fixed size and exact output, including the CPU address even for aliases. -/
def ResetCertificate (n : Nat) (b : Bytes) (xs : List Nat) : Prop :=
  (∀ i ∈ xs, i < n) ∧
    ∀ other : Bytes, (∀ i ∈ xs, other i = b i) → reset n other = reset n b

def probes (l : Layout) := (l.prg.stop - 4) :: (l.prg.stop - 3) :: List.range 16

theorem reset_suffices {n : Nat} {b : Bytes} {l : Layout} (h : inspect n b = some l) :
    ResetCertificate n b (probes l) ∧ (probes l).length = 18 := by
  obtain ⟨vlo,vhi,lo,hi⟩ := vector_offsets h
  refine ⟨⟨?_, ?_⟩, by simp [probes]⟩
  · simp only [probes, List.mem_cons, List.mem_range]
    intros
    omega
  intro other same
  have hdr : inspect n other = inspect n b := by
    apply (header_suffices n b).2
    rw [Nat.min_eq_right (by omega : 16 ≤ n)]
    intro i hi'
    exact same i (by simp [probes,hi'])
  have a := same (l.prg.stop - 4) (by simp [probes])
  have c := same (l.prg.stop - 3) (by simp [probes])
  simp [reset, hdr, h, vlo, vhi, a, c]

theorem chr_independent {n : Nat} {b other : Bytes} {l : Layout}
    (h : inspect n b = some l) (same : ∀ i, i < l.chr.offset → other i = b i) :
    reset n other = reset n b := by
  apply (reset_suffices h).1.2
  obtain ⟨_,_,lo,_⟩ := vector_offsets h
  obtain ⟨_,_,_,_,splitAt,_⟩ := (inspect_iff _ _ _).mp h
  intro i hi
  apply same
  simp only [probes, List.mem_cons, List.mem_range] at hi
  omega

private theorem unique_layout {n : Nat} {b d : Bytes} {l k : Layout}
    (h : inspect n b = some l) (g : inspect n d = some k) : k = l := by
  obtain ⟨_,s,t⟩ := (inspect_iff _ _ _).mp h
  obtain ⟨_,u,v⟩ := (inspect_iff _ _ _).mp g
  rcases l with ⟨⟨_,_⟩,⟨_,_⟩⟩
  rcases k with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp only [Supported, Exact, Segment.stop] at s t u v
  simp only [Layout.mk.injEq, Segment.mk.injEq]
  omega

private theorem required_byte {xs : List Nat} {b : Bytes} (i : Nat)
    (forced : ∀ d : Bytes, (∀ j ∈ xs, d j = b j) → d i = b i) : i ∈ xs := by
  apply Decidable.byContradiction
  intro missing
  let d : Bytes := fun j => if j = i then (if b i = 0 then 1 else 0) else b j
  have eq := forced d fun j hj => by
    have ne : j ≠ i := by intro same; exact missing (same ▸ hj)
    simp [d, ne]
  by_cases zero : b i = 0 <;> simp [d, zero, Ne.symm] at eq

theorem reset_minimum {n : Nat} {b : Bytes} {l : Layout} {e : Entry} {xs : List Nat}
    (h : inspect n b = some l) (ok : reset n b = some e) (cert : ResetCertificate n b xs) :
    probes l ⊆ xs ∧ 18 ≤ xs.length := by
  have fixed : ∀ d : Bytes, (∀ j ∈ xs, d j = b j) →
      inspect n d = some l ∧ ResetSpec d l e := by
    intro d same
    obtain ⟨k,g,s⟩ := (reset_iff _ _ _).mp ((cert.2 d same).trans ok)
    cases unique_layout h g
    exact ⟨g,s⟩
  have header : List.range 16 ⊆ xs := by
    apply (minimum h (xs := xs) ⟨cert.1, ?_⟩).1
    intro d same
    exact (fixed d same).1.trans h.symm
  have pc := (fixed b (fun _ _ => rfl)).2.1
  have pair : ∀ d : Bytes, (∀ j ∈ xs, d j = b j) →
      d (l.prg.stop - 4) = b (l.prg.stop - 4) ∧
      d (l.prg.stop - 3) = b (l.prg.stop - 3) := by
    intro d same
    have eq := (fixed d same).2.1
    have := UInt8.toNat_lt (b (l.prg.stop - 4))
    have := UInt8.toNat_lt (d (l.prg.stop - 4))
    rw [← UInt8.toNat_inj, ← UInt8.toNat_inj]
    omega
  have low := required_byte _ (fun d same => (pair d same).1)
  have high := required_byte _ (fun d same => (pair d same).2)
  have sub : probes l ⊆ xs := by
    intro i hi
    simp only [probes, List.mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · exact low
    · exact high
    exact header hi
  have distinct : (probes l).Nodup := by
    obtain ⟨_,_,lo,_⟩ := vector_offsets h
    simp [probes, List.nodup_cons, List.nodup_range]
    omega
  exact ⟨sub, by simpa [probes] using distinct.length_le_of_subset sub⟩

end AxiomProofs.Recompile.NES
