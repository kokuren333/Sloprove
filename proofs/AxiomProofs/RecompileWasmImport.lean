import AxiomLang.RecompileWasmImport
import AxiomProofs.RecompileWasmData

/-! Import grammar, byte correspondence and initialization at the encoded minimum. -/

open Recompile.Wasm Recompile.Wasm.Import Recompile.Wasm.Zero Recompile.Wasm.Zero.Watris

namespace AxiomProofs.Recompile.Wasm.Import

/-- Exactly n function imports, including both names and each type index. -/
inductive Functions : Nat → Bytes → Prop where
  | nil : Functions 0 []
  | cons {n : Nat} {len idx : UInt8} {field tail : Bytes}
      (size : Frame.Size [len] field.length) (ascii : ∀ x ∈ field, x.toNat < 128)
      (index : idx.toNat < 128) (more : Functions n tail) :
      Functions (n+1) ([3,101,110,118] ++ len :: (field ++ 0 :: idx :: tail))

/-- One memory import after six functions, hence memory index zero.
The final two digits give the minimum and maximum in default pages. -/
def VectorEncoding (payload : Bytes) (pages : Nat) : Prop :=
  payload.length = 84 ∧ ∃ fs lo hi, Functions 6 fs ∧ fs.length = 68 ∧
    Frame.Size [lo] pages ∧ Frame.Size [hi] 1 ∧
    payload = [7] ++ fs ++ [3,101,110,118,6,109,101,109,111,114,121,2,1,lo,hi]

def Declaration (file : Bytes) (pages : Nat) : Prop :=
  ∃ types imports, types.length = 36 ∧ VectorEncoding imports pages ∧
    file.take 132 = Frame.preamble ++ [1,36] ++ types ++ [2,84] ++ imports

private theorem passed {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α} :
    ((guard p >>= fun _ => x) = some y) ↔ p ∧ x = some y := by
  by_cases h : p <;> simp [guard, h, failure]

theorem functions_sound {n : Nat} {xs rest : Bytes} (ok : functions? n xs = some rest) :
    ∃ fs, Functions n fs ∧ xs = fs ++ rest := by
  induction n generalizing xs with
  | zero =>
    cases ok
    exact ⟨_, .nil, rfl⟩
  | succ n ih =>
    rw [functions?, Option.bind_eq_some_iff] at ok
    obtain ⟨tail, first, more⟩ := ok
    obtain ⟨fs, decoded, rfl⟩ := ih more
    rw [function?, passed] at first
    obtain ⟨env, first⟩ := first
    split at first
    · rename_i len body head
      rw [passed] at first
      obtain ⟨⟨short, size, ascii⟩, first⟩ := first
      split at first
      · rename_i kind idx rem splitBody
        rw [passed] at first
        obtain ⟨⟨rfl, index⟩, first⟩ := first
        cases first
        have digit : Frame.Size [len] (body.take len.toNat).length := by
          rw [size]
          exact .short len short
        simp only [List.all_eq_true, decide_eq_true_eq] at ascii
        refine ⟨_, .cons digit ascii index decoded, ?_⟩
        have eq := List.take_append_drop 4 xs
        have parts := List.take_append_drop len.toNat body
        rw [env, head, ← parts, splitBody] at eq
        simp only [envName, List.append_assoc, List.cons_append] at eq ⊢
        exact eq.symm
      · contradiction
    · contradiction

theorem decode_sound {payload : Bytes} {pages : Nat} (ok : decode payload = some pages) :
    pages = 1 ∧ VectorEncoding payload pages := by
  simp only [decode, passed] at ok
  obtain ⟨len, ok⟩ := ok
  rw [List.length_take] at len
  have size : payload.length = 84 := by omega
  cases payload with
  | nil => contradiction
  | cons count entries =>
    rw [passed] at ok
    obtain ⟨rfl, ok⟩ := ok
    replace ok := Option.bind_eq_some_iff.mp ok
    obtain ⟨memory, parsed, ok⟩ := ok
    obtain ⟨fs, funcs, rfl⟩ := functions_sound parsed
    rw [passed] at ok
    obtain ⟨header, ok⟩ := ok
    split at ok
    · rename_i lo hi limits
      rw [passed] at ok
      obtain ⟨⟨rfl, rfl⟩, ok⟩ := ok
      cases ok
      have bytes := List.take_append_drop 13 memory
      rw [header, limits] at bytes
      rw [← bytes] at size ⊢
      refine ⟨rfl, size, fs, 1, 1, funcs, ?_, .short 1 (by decide), .short 1 (by decide), rfl⟩
      simp [memoryHeader, envName] at size
      omega
    · contradiction

theorem minimum_sound {file : Bytes} {pages : Nat} (ok : minimum? file = some pages) :
    pages = 1 ∧ Declaration file pages := by
  simp only [minimum?, passed] at ok
  obtain ⟨⟨len, bytes⟩, parsed⟩ := ok
  obtain ⟨one, vec⟩ := decode_sound parsed
  exact ⟨one, _, _, len, vec, bytes⟩

private theorem one_digit {x : UInt8} (size : Frame.Size [x] 1) : x = 1 := by
  have value : ∀ n, Frame.Size [x] n → x.toNat = n := by
    intro n h
    cases h
    rfl
  exact UInt8.toNat_inj.mp (value 1 size)

/-- Locate the actual descriptor in the file, independently of name contents. -/
theorem descriptor_exact {file : Bytes} (decl : Declaration file 1) :
    (file.drop 128).take 4 = [2,1,1,1] := by
  obtain ⟨types, imports, len, ⟨_, fs, lo, hi, _, width, low, high, rfl⟩, bytes⟩ := decl
  let front := Frame.preamble ++ [1,36] ++ types ++ [2,84,7] ++ fs ++
    [3,101,110,118,6,109,101,109,111,114,121]
  have bound : front.length = 128 := by simp [front, Frame.preamble, len, width]
  have form : file.take 132 = front ++ [2,1,1,1] := by
    rw [bytes, one_digit low, one_digit high]
    simp [front, List.append_assoc]
  have exactBytes := congrArg (List.drop 128) form
  rw [List.drop_take, List.drop_left' bound] at exactBytes
  exact exactBytes

private theorem shared {file pre payload post : Bytes} {stop : Nat}
    (atData : Frame.DataAt file pre payload post stop) :
    file.take 132 = pre.take 132 := by
  obtain ⟨digits, _, len, _, rfl⟩ := atData
  rw [List.append_assoc, List.take_append_of_le_length (by omega)]

private theorem retained_fit {plan : List Segment}
    (ranges : plan.map (fun s => (s.offset, s.stop)) = [(6560,6729), (6736,6792)]) :
    ∀ s ∈ plan, s.stop ≤ capacity 1 := by
  intro s member
  have pair := List.mem_map_of_mem (f := fun t : Segment => (t.offset, t.stop)) member
  rw [ranges] at pair
  simp [capacity] at pair ⊢
  omega

/-- Both files declare the checked capacity. Each ordered write fits
that capacity, and both decoded plans finish with the same memory. -/
theorem plans_sound {facts : Option Evidence} {m : Memory} {input output : Bytes}
    {pages : Nat} {before afterPlan : List Segment}
    (ok : plans? facts m input output = some (pages, before, afterPlan)) :
    pages = 1 ∧ Declaration input pages ∧ Declaration output pages ∧
    facts = some required ∧ (∀ i, 6800 ≤ i → i < 7072 → m i = 0) ∧
    (∀ s ∈ before ++ afterPlan, s.stop ≤ capacity pages) ∧
    ∃ pre post sourceBytes targetBytes c final,
      Frame.Envelope pre post ∧
      Frame.DataAt input pre sourceBytes post 2912 ∧
      Frame.DataAt output pre targetBytes post 2633 ∧
      Data.VectorEncoding sourceBytes before ∧ Data.VectorEncoding targetBytes afterPlan ∧
      afterPlan.map (fun s => (s.offset, s.stop)) = [(6560,6729), (6736,6792)] ∧
      before = afterPlan ++ [last c] ∧ c.length = 272 ∧ (∀ v ∈ c, v = 0) ∧
      (last c).stop = 7072 ∧
      initMemory (capacity pages) before m = .done final ∧
      initMemory (capacity pages) afterPlan m = .done final := by
  unfold plans? at ok
  obtain ⟨p, parsed, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨srcPlan, dstPlan⟩, checked, result⟩ := Option.bind_eq_some_iff.mp rest
  cases result
  obtain ⟨rfl, decl⟩ := minimum_sound parsed
  obtain ⟨hf, fresh, pre, post, src, dst, c, final, env, a, b, enc₁, enc₂, ranges,
    cut, len, zeros, run₁, run₂⟩ := Data.plans_sound checked
  have stop : (last c).stop = 7072 := by simp [Segment.stop, last, len]
  refine ⟨rfl, decl, ?_, hf, fresh, ?_, pre, post, src, dst, c, final, env, a, b,
    enc₁, enc₂, ranges, cut, len, zeros, stop, run₁, run₂⟩
  · unfold Declaration at decl ⊢
    rw [shared b, ← shared a]
    exact decl
  · intro s member
    rw [cut, List.mem_append, List.mem_append, List.mem_singleton] at member
    rcases member with (h | rfl) | h
    · exact retained_fit ranges s h
    · rw [stop]; decide
    · exact retained_fit ranges s h

/-- A different descriptor on either side rules out every successful result. -/
theorem reject_descriptor {facts : Option Evidence} {m : Memory} {input output : Bytes}
    (bad : (input.drop 128).take 4 ≠ [2,1,1,1] ∨ (output.drop 128).take 4 ≠ [2,1,1,1]) :
    plans? facts m input output = none := by
  cases ok : plans? facts m input output with
  | none => rfl
  | some result =>
    obtain ⟨pages, before, afterPlan⟩ := result
    obtain ⟨rfl, src, dst, _⟩ := plans_sound ok
    exact False.elim (bad.elim (· (descriptor_exact src)) (· (descriptor_exact dst)))

end AxiomProofs.Recompile.Wasm.Import
