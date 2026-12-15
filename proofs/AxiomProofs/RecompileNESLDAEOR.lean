import AxiomLang.RecompileNESLDAEOR
import AxiomProofs.RecompileNESLDA

open Recompile.NES AxiomVM

namespace AxiomProofs.Recompile.NES

theorem liftResetLDAEOR_iff (data : ByteArray) (t : LiftedLDAEOR) :
    liftResetLDAEOR data = some t ↔ LDAEORSpec data t := by
  simp only [liftResetLDAEOR, Option.bind_eq_bind, Option.bind_eq_some_iff, guard]
  constructor
  · rintro ⟨lda,first,l,h,i,op,u,check,j,arg,m,read,eq⟩
    cases eq
    obtain ⟨k,g,entry,_,off,load,value,a₁,a₂,b₁,b₂,size⟩ := (liftResetLDA_iff _ _).mp first
    cases Option.some.inj (g.symm.trans h)
    have a := prg_bounds op
    have b := prg_bounds arg
    obtain ⟨_,_,start,_⟩ := (inspect_iff _ _ _).mp h
    rw [windows h] at op arg
    split at op <;> try contradiction
    split at arg <;> try contradiction
    split at check <;> try contradiction
    exact ⟨l,h,entry,by dsimp; omega,off,(Option.some.inj op).symm,(Option.some.inj arg).symm,
      load,value,by assumption,read,a₁,a₂,b₁,b₂,start ▸ a.1,a.2,start ▸ b.1,b.2,size⟩
  · rintro ⟨l,h,entry,hi,off,i,j,load,value,op,arg,a₁,a₂,b₁,b₂,_,_,_,_,size⟩
    have first := (liftResetLDA_iff data t.lda).mpr
      ⟨l,h,entry,by omega,off,load,value,a₁,a₂,b₁,b₂,size⟩
    obtain ⟨_,_,_,_,_,_,low,_⟩ := (resetEntry_iff _ _).mp entry
    refine ⟨_,first,_,h,t.opcodeOffset,?_,(),?_,t.operandOffset,?_,_,arg,rfl⟩
    · rw [windows h, ite_eq_left (by omega), i]
    · simp [op, pure]
    · rw [windows h, ite_eq_left (by omega), j]

/-- In the lower mirror, $BFFD aliases the high byte of the reset vector.
Writing A9 there would change the selected page to $A9. -/
theorem bffd_conflict {data : ByteArray} {l : Layout} {e : Entry}
    (h : inspectBytes data = some l) (one : l.prg.length = 16384)
    (entry : resetEntry data = some e) (pc : e.pc = 0xbffd) :
    liftResetLDAEOR data = none := by
  cases ok : liftResetLDAEOR data with
  | none => rfl
  | some t =>
    obtain ⟨_,_,reset,_,_,_,_,op,_⟩ := (liftResetLDAEOR_iff _ _).mp ok
    cases Option.some.inj (entry.symm.trans reset)
    obtain ⟨k,lo,hi,g,_,read,addr,_,_,off,_⟩ := (resetEntry_iff _ _).mp reset
    cases Option.some.inj (g.symm.trans h)
    obtain ⟨_,_,start,_⟩ := (inspect_iff _ _ _).mp h
    have alias : t.lda.entry.offset = l.prg.stop - 3 := by
      rw [off, pc, Segment.stop, start, one]
      rfl
    rw [alias, read] at op
    cases Option.some.inj op
    have := lo.toNat_lt
    change t.lda.entry.pc = lo.toNat + 256 * 0xa9 at addr
    omega

/-- Both immediate instructions update the same register fields. -/
theorem stepEOR_correct (mask : UInt8) (s : CPU) :
    LDAEffect (s.a ^^^ mask) s (stepEOR mask s) := by
  obtain ⟨n,z,mid,c⟩ := lda_flags s.p (s.a ^^^ mask)
  exact ⟨rfl,rfl,rfl,rfl,n,z,mid,c,UInt16.toNat_add _ _,rfl⟩

theorem stepLDAEOR_correct (t : LiftedLDAEOR) (s : CPU) :
    (stepLDAEOR t s = none ↔ s.pc.toNat ≠ t.lda.entry.pc) ∧
    (s.pc.toNat = t.lda.entry.pc → ∃ m r,
      stepLDA t.lda s = some m ∧ LDAEffect t.lda.imm s m ∧
      r = stepEOR t.mask m ∧ stepLDAEOR t s = some r ∧ LDAEOREffect t s r) := by
  obtain ⟨reject,accept⟩ := stepLDA_correct t.lda s
  constructor
  · simpa [stepLDAEOR] using reject
  intro pc
  obtain ⟨m,first,load⟩ := accept pc
  refine ⟨m,stepEOR t.mask m,first,load,rfl,by simp [stepLDAEOR, first],?_⟩
  obtain ⟨a,x,y,sp,_,_,p,c,next,cycles⟩ := load
  obtain ⟨a',x',y',sp',n,z,p',c',next',cycles'⟩ := stepEOR_correct t.mask m
  exact ⟨a'.trans (by rw [a]),x'.trans x,y'.trans y,sp'.trans sp,
    by rw [a']; exact n,by rw [a']; exact z,p'.trans p,c'.trans c,by omega,by omega⟩

theorem lda_eor_run_bits (t : LiftedLDAEOR) (s r : CPU) (step : stepLDAEOR t s = some r) :
    compile t.value.source = some t.value.lower ∧ budget t.value.source = some (1,1) ∧
    runEncoded 1 1 [] t.bits = some (.inl (.ok (.int r.a.toNat))) := by
  obtain ⟨reject,accept⟩ := stepLDAEOR_correct t s
  obtain ⟨_,_,_,_,_,ok,effect⟩ := accept (by grind)
  cases Option.some.inj (ok.symm.trans step)
  refine ⟨rfl,rfl,?_⟩
  rw [LiftedLDAEOR.bits, runEncoded_encodeCode, effect.1]
  rfl

theorem lda_eor_vm_limits (t : LiftedLDAEOR) :
    runEncoded 1 0 [] t.bits = some (.inr ()) ∧
    runEncoded 0 1 [] t.bits = some (.inl (.error .stackOverflow)) ∧
    t.bits.length = (t.lda.imm ^^^ t.mask).toNat + 6 := by
  rw [LiftedLDAEOR.bits, runEncoded_encodeCode, runEncoded_encodeCode]
  refine ⟨rfl,rfl,?_⟩
  change (encodeCode [.pushInt (.ofNat (t.lda.imm ^^^ t.mask).toNat)]).length = _
  simp [encodeCode, encodeInstr, encodeInt, encodeNat_length]

theorem lda_eor_vm_minimum (t : LiftedLDAEOR) (u : _root_.Recompile.IntSum)
    (same : u.source.eval .nil = t.value.source.eval .nil) :
    t.bits.length ≤ (encodeCode u.lower).length := by
  have bound := lower_bits u
  rw [same] at bound
  change (t.lda.imm ^^^ t.mask).toNat + 6 + 10 * u.adds ≤ _ at bound
  rw [(lda_eor_vm_limits t).2.2]
  omega

end AxiomProofs.Recompile.NES
