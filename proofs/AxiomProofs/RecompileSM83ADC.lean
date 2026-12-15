import AxiomLang.RecompileSM83ADC

/-! Carry-aware lifting, ordinary fetch accounting and a signed offset bound. -/

open AxiomLang AxiomVM Recompile.SM83.ADC
open Recompile.SM83 (State AF)
open Recompile.Wasm (Bytes constant small)

namespace AxiomProofs.Recompile.SM83.ADC

theorem lift_iff (b : Bytes) (x : UInt8) : lift b = some x ↔ b = [0xce,x] := by
  match b with
  | [] | [_] | _ :: _ :: _ :: _ => simp [lift]
  | [op,y] => by_cases h : op = 0xce <;> simp [lift, h]

theorem compile_source (x : UInt8) :
    compile (source x) = some (code x) ∧ budget (source x) = some (5,2) := ⟨rfl,rfl⟩

theorem sum_eq (a x : UInt8) (c : Bool) :
    (sum a x c).toNat = a.toNat + x.toNat + c.toNat := by
  simp [sum, source, Expr.eval, Var.lookup]
  omega

theorem execute (a x : UInt8) (c : Bool) (m k : Nat) :
    exec (m+2) [.int a.toNat, .int c.toNat] (k+5) (code x) [] =
      .cont [.int (sum a x c)] k := by
  have h0 : 0 < m+2 := by omega
  have h1 : 1 < m+2 := by omega
  simp [code, exec, step, h0, h1, sum, source, Expr.eval, Var.lookup]

theorem run_bits (a x : UInt8) (c : Bool) (m k : Nat) :
    runEncoded (m+2) (k+5) [.int a.toNat, .int c.toNat] (bits x) =
      some (.inl (.ok (.int (sum a x c)))) := by
  rw [bits, runEncoded_encodeCode, AxiomVM.run, execute]

/-- Even the extreme candidate offsets keep both additions in signed i32. -/
theorem add32_exact (a : UInt8) (c : Bool) (k : Offset) :
    Recompile.Wasm.add32 (Recompile.Wasm.add32 a.toNat c.toNat) k.val =
      (a.toNat : Int) + c.toNat + k.val := by
  have := a.toNat_lt
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have hk := k.property
  unfold Recompile.Wasm.add32
  omega

private theorem flags (a x : UInt8) (c : Bool) :
    let t := a.toNat + x.toNat + c.toNat
    (t % 256 % 16 < x.toNat % 16 + c.toNat ↔
      16 ≤ a.toNat % 16 + x.toNat % 16 + c.toNat) ∧
    (t % 256 < x.toNat + c.toNat ↔ 256 ≤ t) := by
  have := a.toNat_lt
  have := x.toNat_lt
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  dsimp
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 256)]
  omega

/-- One zero-input probe is necessary and sufficient for the offset class. -/
theorem valid_iff (k : Offset) (x : UInt8) :
    (∀ a c, eval k a x c = arithmetic a x c) ↔ k.val % 256 = (x.toNat : Int) := by
  have hx := x.toNat_lt
  constructor
  · intro ok
    have h := congrArg (fun v : AF => v.a.toNat) (ok 0 false)
    simp [eval, arithmetic, sum_eq] at h
    omega
  · intro hk a c
    have hr : (((a.toNat : Int) + c.toNat + k.val) % 256).toNat =
        (a.toNat + x.toNat + c.toNat) % 256 := by omega
    have ha : UInt8.ofNat ((a.toNat + x.toNat + c.toNat) % 256) =
        UInt8.ofNat (a.toNat + x.toNat + c.toNat) := by
      rw [← UInt8.toNat_inj]; simp
    simp only [eval, arithmetic, sum_eq, hr, ha, (flags a x c).1, (flags a x c).2]

theorem baseline (a x : UInt8) (c : Bool) :
    eval (unsigned x) a x c = arithmetic a x c := by
  apply (valid_iff _ _).mpr _ a c
  simp only [unsigned]
  have := x.toNat_lt
  omega

theorem signed_correct (a x : UInt8) (c : Bool) :
    eval (signed x) a x c = arithmetic a x c := by
  apply (valid_iff _ _).mpr _ a c
  simp only [signed]
  have := x.toNat_lt
  split <;> omega

theorem post_fetch (x : UInt8) (s : State) :
    postFetch x s = {s with af := arithmetic s.af.a x s.af.c} := by
  simp [postFetch, signed_correct]

theorem step_iff (b : Bytes) (s t : State) :
    stepAdcImm b s = some t ↔ ∃ x, b = [0xce,x] ∧ t = spec x s := by
  have pc : s.pc + 2 = UInt16.ofNat ((s.pc.toNat + 2) % 65536) := by
    rw [← UInt16.toNat_inj, UInt16.toNat_add]
    simp
  simp [stepAdcImm, Option.bind_eq_some_iff, lift_iff, post_fetch, pc, spec]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem recompile_iff (b out : Bytes) :
    recompile b = some out ↔ ∃ x, b = [0xce,x] ∧ out = emit (signed x) x := by
  simp [recompile, Option.map_eq_some_iff, lift_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

def cost (k : Int) : Nat :=
  if k = 0 then 0 else if -64 ≤ k ∧ k < 64 then 3 else 4

private theorem bump_size (k : Int) : (bump k).length = cost k := by
  simp only [bump, constant, small, decide_eq_true_eq, cost]
  split
  · rfl
  · split <;> rfl

theorem emit_size (k : Offset) (x : UInt8) :
    (emit k x).length = 76 + cost k.val + cost (x.toNat % 16 : Nat) + cost x.toNat := by
  have hh : header.length = 29 := rfl
  simp only [emit, body, List.length_append, hh, bump_size, List.length_cons, List.length_nil]
  omega

theorem frame_fits (k : Offset) (x : UInt8) : (body k x).length + 4 < 128 := by
  have len := emit_size k x
  have hh : header.length = 29 := rfl
  have bound (n : Int) : cost n ≤ 4 := by
    unfold cost
    repeat' split
    all_goals decide
  simp only [emit, List.length_append, hh, List.length_cons, List.length_nil] at len
  have hk := bound k.val
  have hh' := bound (x.toNat % 16 : Nat)
  have hx := bound x.toNat
  omega

theorem savings (x : UInt8) :
    (emit (unsigned x) x).length =
      (emit (signed x) x).length + (if 192 ≤ x.toNat then 1 else 0) := by
  rw [emit_size, emit_size]
  have hx := x.toNat_lt
  have h : cost (unsigned x).val =
      cost (signed x).val + (if 192 ≤ x.toNat then 1 else 0) := by
    by_cases lo : x.toNat < 128
    · simp [unsigned, signed, lo, show ¬ 192 ≤ x.toNat by omega]
    · have large (n : Int) (h : 128 ≤ n) (hh : n < 256) :
          cost n = cost (n - 256) + (if 192 ≤ n then 1 else 0) := by
        unfold cost
        repeat' split
        all_goals omega
      have cut : (192 : Int) ≤ x.toNat ↔ 192 ≤ x.toNat := by omega
      simpa [unsigned, signed, lo, cut] using large x.toNat (by omega) (by omega)
  rw [h]
  omega

theorem minimum (x : UInt8) (k : Offset) (ok : ∀ a c, eval k a x c = arithmetic a x c) :
    (emit (signed x) x).length ≤ (emit k x).length := by
  have hk := (valid_iff k x).mp ok
  rw [emit_size, emit_size]
  have h : cost (signed x).val ≤ cost k.val := by
    simp only [signed, cost]
    repeat' split
    all_goals omega
  omega

end AxiomProofs.Recompile.SM83.ADC
