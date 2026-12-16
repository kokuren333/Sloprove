import AxiomLang.RecompileWasmData
import AxiomProofs.RecompileWasmFrame

/-! Exact section payload grammar and correspondence with the ordered writes. -/

open Recompile.Wasm Recompile.Wasm.Data Recompile.Wasm.Zero Recompile.Wasm.Zero.Watris

namespace AxiomProofs.Recompile.Wasm.Data

/-- Positive-sign terminal digit, with the continuation bit removed
from the low digit in the two-byte case. -/
inductive Offset : Bytes → Nat → Prop where
  | short (x : UInt8) (pos : x.toNat < 64) : Offset [x] x.toNat
  | long (x y : UInt8) (cont : 128 ≤ x.toNat) (pos : y.toNat < 64)
      (minimal : 64 ≤ x.toNat - 128 + 128 * y.toNat) :
      Offset [x,y] (x.toNat - 128 + 128 * y.toNat)

/-- The only empty plan consumes no bytes. Every step consumes exactly
one active memory-0 expression, a length field and the indicated bytes. -/
inductive Entries : Bytes → List Segment → Prop where
  | nil : Entries [] []
  | cons {imm digits payload tail : Bytes} {addr : Nat} {rest : List Segment}
      (offset : Offset imm addr) (size : Frame.Size digits payload.length)
      (bound : payload.length ≤ 272) (more : Entries tail rest) :
      Entries (0 :: 65 :: (imm ++ 11 :: (digits ++ (payload ++ tail))))
        (⟨addr, payload⟩ :: rest)

def VectorEncoding (xs : Bytes) (plan : List Segment) : Prop :=
  xs.length ≤ 518 ∧ plan.length ≤ 3 ∧
    ∃ count body, Frame.Size count plan.length ∧ xs = count ++ body ∧ Entries body plan

theorem offset_sound {xs rest : Bytes} {addr : Nat} (ok : offset? xs = some (addr, rest)) :
    ∃ imm, Offset imm addr ∧ xs = imm ++ rest := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [offset?.eq_def] at ok
    dsimp only at ok
    split at ok
    · rename_i pos
      cases ok
      exact ⟨_, .short x pos, rfl⟩
    · cases xs with
      | nil => contradiction
      | cons y ys =>
        dsimp only at ok
        split at ok
        · rename_i h
          cases ok
          exact ⟨_, .long x y h.1 h.2.1 h.2.2, rfl⟩
        · contradiction

theorem segment_sound {xs tail : Bytes} {s : Segment} {rest : List Segment}
    (ok : segment? xs = some (s, tail)) (more : Entries tail rest) :
    Entries xs (s :: rest) := by
  unfold segment? at ok
  split at ok <;> try contradiction
  rename_i addr n body header
  split at ok <;> try contradiction
  rename_i bounds
  cases ok
  rw [header?.eq_def] at header
  split at header <;> try contradiction
  split at header <;> try contradiction
  rename_i h
  obtain ⟨rfl, rfl⟩ := h
  split at header <;> try contradiction
  rename_i start endOp afterImm parsed
  split at header <;> try contradiction
  rename_i hEnd
  subst endOp
  obtain ⟨⟨len, payload⟩, size, eq⟩ := Option.map_eq_some_iff.mp header
  cases eq
  obtain ⟨imm, off, hImm⟩ := offset_sound parsed
  obtain ⟨digits, enc, hSize⟩ := Frame.size_sound size
  rw [hImm, hSize]
  conv => lhs; rw [← List.take_append_drop n body]
  exact .cons off (bounds.2.symm ▸ enc) (bounds.2.symm ▸ bounds.1) more

theorem entries_sound {xs : Bytes} {plan : List Segment} {n : Nat}
    (ok : entries? n xs = some plan) : plan.length = n ∧ Entries xs plan := by
  induction n generalizing xs plan with
  | zero =>
    cases xs with
    | nil => cases ok; exact ⟨rfl, .nil⟩
    | cons => contradiction
  | succ n ih =>
    rw [entries?] at ok
    split at ok
    · contradiction
    · rename_i s tail parsed
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len, more⟩ := ih hrest
      exact ⟨by simp [len], segment_sound parsed more⟩

theorem decode_sound {xs : Bytes} {plan : List Segment} (ok : decode xs = some plan) :
    VectorEncoding xs plan := by
  cases xs with
  | nil => contradiction
  | cons count body =>
    rw [decode] at ok
    split at ok
    · rename_i h
      obtain ⟨len, entries⟩ := entries_sound ok
      simp only [List.length_take] at h
      refine ⟨by rw [List.length_cons]; omega, by omega, [count], body, ?_, rfl, entries⟩
      rw [len]
      exact .short count (by omega)
    · contradiction

open Frame

private theorem readSegment {xs payload tail : Bytes} {addr n : Nat}
    (header : header? xs = some (addr, n, payload ++ tail))
    (len : payload.length = n) (limit : n ≤ 272) :
    segment? xs = some (⟨addr, payload⟩, tail) := by
  unfold segment?
  rw [header]
  dsimp only
  rw [List.take_left' len, List.drop_left' len, ite_eq_left ⟨limit, len⟩]

private theorem first (a tail : Bytes) (ha : a.length = 169) :
    segment? ([0,65,160,51,11,169,1] ++ (a ++ tail)) = some (⟨6560,a⟩, tail) :=
  readSegment (by rfl) ha (by decide)

private theorem second (b tail : Bytes) (hb : b.length = 56) :
    segment? ([0,65,208,52,11,56] ++ (b ++ tail)) = some (⟨6736,b⟩, tail) :=
  readSegment (by rfl) hb (by decide)

private theorem third (c : Bytes) (hc : c.length = 272) :
    segment? ([0,65,144,53,11,144,2] ++ c) = some (last c, []) :=
  readSegment (by rw [List.append_nil]; rfl) hc (by decide)

theorem original_decode {a b c : Bytes} (ha : a.length = 169) (hb : b.length = 56)
    (hc : c.length = 272) :
    decode (originalData a b c) = some (prior a b ++ [last c]) := by
  let tail := [0,65,144,53,11,144,2] ++ c
  have form : originalData a b c = 3 :: (retained a b ++ tail) := by
    simp [originalData, tail, List.append_assoc]
  have len : ((retained a b ++ tail).take 518).length < 518 := by
    simp [retained, tail, ha, hb, hc]
  rw [form, decode, ite_eq_left ⟨by decide, len⟩]
  change entries? 3 _ = _
  unfold retained
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      entries?, first a _ ha]
  simp only [entries?, second b tail hb, tail, third c hc]
  rfl

theorem pilot_decode {a b : Bytes} (ha : a.length = 169) (hb : b.length = 56) :
    decode (pilotData a b) = some (prior a b) := by
  have len : ((retained a b).take 518).length < 518 := by
    simp [retained, ha, hb]
  change decode (2 :: retained a b) = _
  rw [decode, ite_eq_left ⟨by decide, len⟩]
  change entries? 2 _ = _
  have hb' := second b [] hb
  rw [List.append_nil] at hb'
  unfold retained
  rw [List.append_assoc, List.append_assoc, entries?, first a _ ha]
  simp only [entries?, hb']
  rfl

/-- Recover the exact slice from the section proof, including its header width. -/
private theorem slice_eq {file pre payload post : Bytes} {n : Nat}
    (framed : DataAt file pre payload post (2394 + n)) (len : payload.length = n) :
    (file.drop 2394).take n = payload := by
  obtain ⟨digits, _, hp, stop, rfl⟩ := framed
  have cut : (pre ++ (11 :: digits)).length = 2394 := by
    rw [List.length_append, List.length_cons]
    omega
  have regroup : pre ++ (11 :: (digits ++ payload)) ++ post =
      (pre ++ (11 :: digits)) ++ (payload ++ post) := by simp [List.append_assoc]
  rw [regroup, List.drop_left' cut, List.take_left' len]

/-- Every pair accepted by the existing frame and proposal checks
decodes successfully. The decoder introduces no new refusals. -/
theorem verify_decodes {facts : Option Evidence} {m : Memory} {input output : Bytes}
    (ok : Recompile.Wasm.Frame.verify facts m input output = true) :
    facts = some required ∧ (∀ i, 6800 ≤ i → i < 7072 → m i = 0) ∧
    ∃ pre a b c post final,
      Envelope pre post ∧
      a.length = 169 ∧ b.length = 56 ∧ c.length = 272 ∧ (∀ v ∈ c, v = 0) ∧
      DataAt input pre (originalData a b c) post 2912 ∧
      DataAt output pre (pilotData a b) post 2633 ∧
      VectorEncoding (originalData a b c) (prior a b ++ [last c]) ∧
      VectorEncoding (pilotData a b) (prior a b) ∧
      plans? facts m input output = some (prior a b ++ [last c], prior a b) ∧
      initMemory 65536 (prior a b ++ [last c]) m = .done final ∧
      initMemory 65536 (prior a b) m = .done final := by
  obtain ⟨hf, _, _, fresh, pre, a, b, c, post, final, env, _, ha, hb, hc, zeros,
    src, dst, run₁, run₂⟩ := Frame.verify_sound ok
  have len₁ : (originalData a b c).length = 518 := by
    simp [originalData, retained, ha, hb, hc]
  have len₂ : (pilotData a b).length = 239 := by
    simp [pilotData, retained, ha, hb]
  have orig := original_decode ha hb hc
  have pilot := pilot_decode ha hb
  refine ⟨hf, fresh, pre, a, b, c, post, final, env, ha, hb, hc, zeros, src, dst,
    decode_sound orig, decode_sound pilot, ?_, run₁, run₂⟩
  unfold plans?
  rw [ok, slice_eq src len₁, slice_eq dst len₂, orig, pilot]
  rfl

/-- The returned plans describe both complete data vectors and leave
the same initialized memory under the checked contract. -/
theorem plans_sound {facts : Option Evidence} {m : Memory} {input output : Bytes}
    {before afterPlan : List Segment}
    (ok : plans? facts m input output = some (before, afterPlan)) :
    facts = some required ∧ (∀ i, 6800 ≤ i → i < 7072 → m i = 0) ∧
    ∃ pre post sourceBytes targetBytes c final,
      Envelope pre post ∧
      DataAt input pre sourceBytes post 2912 ∧ DataAt output pre targetBytes post 2633 ∧
      VectorEncoding sourceBytes before ∧ VectorEncoding targetBytes afterPlan ∧
      afterPlan.map (fun s => (s.offset, s.stop)) = [(6560,6729), (6736,6792)] ∧
      before = afterPlan ++ [last c] ∧ c.length = 272 ∧ (∀ v ∈ c, v = 0) ∧
      initMemory 65536 before m = .done final ∧ initMemory 65536 afterPlan m = .done final := by
  have verified : Recompile.Wasm.Frame.verify facts m input output = true := by
    cases h : Recompile.Wasm.Frame.verify facts m input output with
    | true => rfl
    | false => unfold plans? at ok; rw [h] at ok; contradiction
  obtain ⟨hf, fresh, pre, a, b, c, post, final, env, ha, hb, hc, zeros, src, dst,
    enc₁, enc₂, both, run₁, run₂⟩ := verify_decodes verified
  rw [both] at ok
  cases ok
  refine ⟨hf, fresh, pre, post, _, _, c, final, env, src, dst, enc₁, enc₂, ?_,
    rfl, hc, zeros, run₁, run₂⟩
  simp [prior, Segment.stop, ha, hb]

end AxiomProofs.Recompile.Wasm.Data
