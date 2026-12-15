import AxiomLang.RecompileNESLDA
import AxiomProofs.RecompileNESReset
import AxiomProofs.RecompilePrefix

open AxiomVM Recompile.NES

namespace AxiomProofs.Recompile.NES

theorem liftLDA_iff (n : Nat) (b : Bytes) (t : LiftedLDA) :
    liftLDA n b = some t ↔ ∃ l, inspect n b = some l ∧ LDASpec b l t := by
  cases h : inspect n b with
  | none => simp [liftLDA, h]
  | some l =>
    rcases t with ⟨⟨pc,i⟩,j,v⟩
    simp only [liftLDA, h, Option.bind_eq_bind, Option.bind_some, windows h]
    split
    · simp only [Option.bind_some, guard]
      split <;> simp [LDASpec, ResetSpec, failure, pure] <;> grind
    · simp [LDASpec, ResetSpec]
      grind

theorem lda_bounds {n : Nat} {b : Bytes} {l : Layout} {t : LiftedLDA}
    (h : inspect n b = some l) (ok : LDASpec b l t) :
    16 ≤ t.entry.offset ∧ t.entry.offset < l.prg.stop ∧
    16 ≤ t.operandOffset ∧ t.operandOffset < l.prg.stop ∧ l.prg.stop ≤ n := by
  obtain ⟨⟨_,low,high,eq⟩,limit,operand,_⟩ := ok
  have op : prgOffset l t.entry.pc = some t.entry.offset := by
    rw [windows h, ite_eq_left ⟨low,high⟩, eq]
  have arg : prgOffset l (t.entry.pc + 1) = some t.operandOffset := by
    rw [windows h, ite_eq_left (by omega), operand]
  obtain ⟨_,_,start,_,adj,_,eof⟩ := (inspect_iff _ _ _).mp h
  have a := prg_bounds op
  have c := prg_bounds arg
  unfold Segment.stop at eof
  omega

theorem liftResetLDA_iff (data : ByteArray) (t : LiftedLDA) :
    liftResetLDA data = some t ↔ ∃ l, inspectBytes data = some l ∧
      resetEntry data = some t.entry ∧ t.entry.pc < 0xffff ∧
      t.operandOffset = windowOffset l (t.entry.pc + 1) ∧
      data[t.entry.offset]? = some 0xa9 ∧ data[t.operandOffset]? = some t.imm ∧
      16 ≤ t.entry.offset ∧ t.entry.offset < l.prg.stop ∧
      16 ≤ t.operandOffset ∧ t.operandOffset < l.prg.stop ∧ l.prg.stop ≤ data.size := by
  unfold liftResetLDA inspectBytes resetEntry
  rw [liftLDA_iff, reset_iff]
  constructor
  · rintro ⟨l,h,spec⟩
    have bounds := lda_bounds h spec
    obtain ⟨e,hi,j,op,arg⟩ := spec
    dsimp only at op arg
    refine ⟨l,h,⟨l,h,e⟩,hi,j,?_,?_,bounds⟩
    · rw [getElem?_pos data _ (by omega : t.entry.offset < data.size)] at op ⊢
      exact congrArg some op
    · rw [getElem?_pos data _ (by omega : t.operandOffset < data.size)] at arg ⊢
      exact congrArg some arg
  · rintro ⟨l,h,⟨k,g,e⟩,hi,j,op,arg,_⟩
    cases Option.some.inj (g.symm.trans h)
    exact ⟨_,h,e,hi,j,by simp [op],by simp [arg]⟩

theorem lda_flags (p v : UInt8) :
    let r := ldaFlags p v
    (128 ≤ r.toNat ↔ 128 ≤ v.toNat) ∧ (r.toNat % 4 ≥ 2 ↔ v = 0) ∧
    r.toNat / 4 % 32 = p.toNat / 4 % 32 ∧ r.toNat % 2 = p.toNat % 2 := by
  have := v.toNat_lt
  simp only [ldaFlags, UInt8.toNat_ofNat', Nat.reducePow]
  have small : p.toNat % 128 / 4 < 32 := by omega
  have top : v.toNat / 128 ≤ 1 := by omega
  have mid : p.toNat % 128 / 4 = p.toNat / 4 % 32 := by omega
  split <;> rename_i hz <;> simp only [hz, UInt8.toNat_zero, iff_true, iff_false] <;>
    rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem stepLDA_correct (t : LiftedLDA) (s : CPU) :
    (stepLDA t s = none ↔ s.pc.toNat ≠ t.entry.pc) ∧
    (s.pc.toNat = t.entry.pc → ∃ r, stepLDA t s = some r ∧ LDAEffect t.imm s r) := by
  constructor
  · simp [stepLDA]
  intro pc
  obtain ⟨n,z,mid,c⟩ := lda_flags s.p t.imm
  unfold stepLDA
  rw [ite_eq_left pc]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,n,z,mid,c,UInt16.toNat_add _ _,rfl⟩

theorem lda_run_bits (t : LiftedLDA) (s r : CPU) (step : stepLDA t s = some r) :
    compile t.value.source = some t.value.lower ∧ budget t.value.source = some (1,1) ∧
    runEncoded 1 1 [] t.bits = some (.inl (.ok (.int r.a.toNat))) := by
  unfold stepLDA at step
  split at step
  · cases step
    refine ⟨rfl,rfl,?_⟩
    rw [LiftedLDA.bits, runEncoded_encodeCode]
    rfl
  contradiction

theorem lda_vm_limits (t : LiftedLDA) :
    runEncoded 1 0 [] t.bits = some (.inr ()) ∧
    runEncoded 0 1 [] t.bits = some (.inl (.error .stackOverflow)) ∧
    t.bits.length = t.imm.toNat + 6 := by
  rw [LiftedLDA.bits, runEncoded_encodeCode, runEncoded_encodeCode]
  refine ⟨rfl,rfl,?_⟩
  change (encodeCode [.pushInt (.ofNat t.imm.toNat)]).length = _
  simp [encodeCode, encodeInstr, encodeInt, encodeNat_length]

theorem lda_vm_minimum (t : LiftedLDA) (u : _root_.Recompile.IntSum)
    (same : u.source.eval .nil = t.value.source.eval .nil) :
    t.bits.length ≤ (encodeCode u.lower).length := by
  have bound := lower_bits u
  rw [same] at bound
  change t.imm.toNat + 6 + 10 * u.adds ≤ _ at bound
  rw [(lda_vm_limits t).2.2]
  omega

/-! Fixed file size, arbitrary byte completions. The operand may already
be a reset-vector byte, so adding two to the reset minimum is unsound. -/

def LDACertificate (n : Nat) (b : Bytes) (xs : List Nat) : Prop :=
  (∀ i ∈ xs, i < n) ∧
    ∀ d : Bytes, (∀ i ∈ xs, d i = b i) → liftLDA n d = liftLDA n b

def ldaProbes (l : Layout) (t : LiftedLDA) : List Nat :=
  ((probes l).insert t.entry.offset).insert t.operandOffset

theorem lda_suffices {n : Nat} {b : Bytes} {l : Layout} {t : LiftedLDA}
    (h : inspect n b = some l) (ok : liftLDA n b = some t) :
    LDACertificate n b (ldaProbes l t) ∧ (ldaProbes l t).length ≤ 20 := by
  obtain ⟨k,g,spec⟩ := (liftLDA_iff _ _ _).mp ok
  cases Option.some.inj (g.symm.trans h)
  have bounds := lda_bounds g spec
  obtain ⟨⟨pc,low,high,eq⟩,limit,j,op,arg⟩ := spec
  obtain ⟨base,len⟩ := reset_suffices g
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    simp only [ldaProbes, List.mem_insert_iff] at hi
    rcases hi with rfl|rfl|rest
    · omega
    · omega
    exact base.1 _ rest
  · intro d same
    simp only [ldaProbes, List.mem_insert_iff, probes, List.mem_cons, List.mem_range] at same
    have hdr : inspect n d = inspect n b := by
      apply (header_suffices n b).2
      intro i hi
      have lt := Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.min_le_right _ _)
      exact same i (by simp [lt])
    rw [ok, liftLDA_iff]
    refine ⟨l,hdr.trans g,⟨?_,low,high,eq⟩,limit,j,?_,?_⟩
    · rw [same (l.prg.stop - 4) (by simp), same (l.prg.stop - 3) (by simp)]
      exact pc
    · exact (same _ (by simp)).trans op
    · exact (same _ (by simp)).trans arg
  · rw [ldaProbes, List.length_insert, List.length_insert, len]
    split <;> split <;> omega

private theorem insert_nodup {xs : List Nat} (h : xs.Nodup) (i : Nat) :
    (xs.insert i).Nodup := by
  by_cases hi : i ∈ xs <;> simp [hi, h]

theorem lda_minimum {n : Nat} {b : Bytes} {l : Layout} {t : LiftedLDA} {xs : List Nat}
    (h : inspect n b = some l) (ok : liftLDA n b = some t) (cert : LDACertificate n b xs) :
    ldaProbes l t ⊆ xs ∧ (ldaProbes l t).length ≤ xs.length := by
  have fixed : ∀ d : Bytes, (∀ i ∈ xs, d i = b i) →
      reset n d = some t.entry ∧ d t.entry.offset = 0xa9 ∧ d t.operandOffset = t.imm := by
    intro d same
    obtain ⟨k,g,e,_,_,op,arg⟩ := (liftLDA_iff _ _ _).mp ((cert.2 d same).trans ok)
    exact ⟨(reset_iff _ _ _).mpr ⟨k,g,e⟩,op,arg⟩
  obtain ⟨entry,op,arg⟩ := fixed b (fun _ _ => rfl)
  have sub := (reset_minimum h entry (xs := xs)
    ⟨cert.1,fun d same => (fixed d same).1.trans entry.symm⟩).1
  have need : ∀ i, (∀ d : Bytes, (∀ j ∈ xs, d j = b j) → d i = b i) → i ∈ xs := by
    intro i locked
    apply Decidable.byContradiction
    intro missing
    let d : Bytes := fun j => if j = i then (if b i = 0 then 1 else 0) else b j
    have eq := locked d fun j hj => by
      have ne : j ≠ i := fun same => missing (same ▸ hj)
      simp [d, ne]
    by_cases zero : b i = 0 <;> simp [d, zero, Ne.symm] at eq
  have all : ldaProbes l t ⊆ xs := by
    intro i hi
    simp only [ldaProbes, List.mem_insert_iff] at hi
    rcases hi with rfl|rfl|rest
    · exact need _ fun d same => (fixed d same).2.2.trans arg.symm
    · exact need _ fun d same => (fixed d same).2.1.trans op.symm
    exact sub rest
  have distinct : (probes l).Nodup := by
    obtain ⟨_,_,lo,_⟩ := vector_offsets h
    simp [probes, List.nodup_cons, List.nodup_range]
    omega
  exact ⟨all, (insert_nodup (insert_nodup distinct _) _).length_le_of_subset all⟩

end AxiomProofs.Recompile.NES
