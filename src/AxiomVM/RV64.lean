import AxiomVM.SessionEntry

namespace AxiomVM.RV64
open AxiomLang Kernel

/-- Single-byte transport. Policy, fuel and boot configuration are local. -/
def decode (n : Nat) : Option Raw :=
  if 65 ≤ n && n ≤ 90 then some (.litInt (n - 65 : Nat))
  else if 97 ≤ n && n ≤ 122 then some (.add (.litInt (n - 97 : Nat)) (.litInt 2))
  else if n == 63 then some (.litBool true)
  else none

def receive (n : Nat) : Option (KernelState × Nat) :=
  (decode n).bind (sessionRunRaw 3 1 3)

theorem origin {n : Nat} {out : KernelState × Nat} (h : receive n = some out) :
    ∃ raw, decode n = some raw ∧ sessionRunRaw 3 1 3 raw = some out := by
  cases he : decode n with
  | none => simp [receive, he] at h
  | some r => exact ⟨r, rfl, by simpa [receive, he] using h⟩

/-- 0 rejected, 1 malformed, 2 boot mismatch, 3 inconsistent.
    Success encodes the actual charge and nonnegative integer result. -/
@[export axiom_rv_receive]
def dispatchByte (b : UInt32) : UInt32 :=
  if b == 33 then
    let bad := { artifactState [.pushInt 3] with capacity := 2 }
    if restoreCheckBase bad && (bootSession bad).isNone then 2 else 3
  else
    match receive b.toNat with
    | none => if (decode b.toNat).isSome then 0 else 1
    | some (s, used) =>
      match s.finished with
      | [(1, [.int (.ofNat v)])] =>
        if s.ready.isEmpty && s.trapped.isEmpty && v < 100 && 0 < used && used ≤ 3
        then (100 * used + v).toUInt32 else 3
      | _ => 3

#print axioms origin
end AxiomVM.RV64
