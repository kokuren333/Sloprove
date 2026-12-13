import AxiomVM.SessionEntry

namespace SessionReplyEncoding
open AxiomLang AxiomVM AxiomVM.Kernel

private def wide (used v : Nat) : UInt32 := (100 * used + v).toUInt32
private def narrow (used v : Nat) : UInt32 :=
  (100 : UInt32) * used.toUInt32 + v.toUInt32

-- Modular equality alone does not imply that a reply is unambiguous.
theorem sameWord (used v : Nat) : wide used v = narrow used v := by
  simp [wide, narrow, Nat.toUInt32, UInt32.ofNat_add, UInt32.ofNat_mul]

theorem recover (used v : Nat) (lo : 0 < used) (hi : used ≤ 3) (digit : v < 100) :
    let n := (narrow used v).toNat
    100 ≤ n ∧ n ≤ 399 ∧ n / 100 = used ∧ n % 100 = v := by
  rw [← sameWord]
  simp only [wide, Nat.toUInt32, UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show 100 * used + v < 2^32 by omega)]
  omega

private def checked (encode : Nat → Nat → UInt32) (used v : Nat) : UInt32 :=
  if v < 100 && 0 < used && used ≤ 3 then encode used v else 3

-- Check the original Nat arguments before any narrowing.
example : checked narrow 1 0 = 100 ∧ checked narrow 3 99 = 399 := by decide
example : checked narrow 0 0 = 3 ∧ checked narrow 4 0 = 3 ∧
    checked narrow 1 100 = 3 ∧ checked narrow 1 (2^32) = 3 ∧
    checked narrow (2^64 + 1) 0 = 3 := by decide
example : narrow 1 100 = narrow 2 0 ∧ narrow 1 (2^32) = narrow 1 0 := by decide

private def reply (encode : Nat → Nat → UInt32) (raw : Raw) : UInt32 :=
  match sessionRunRaw 3 1 3 raw with
  | none => 0
  | some (s, used) =>
    match s.finished with
    | [(1, [.int (.ofNat v)])] =>
      if s.ready.isEmpty && s.trapped.isEmpty then checked encode used v else 3
    | _ => 3

theorem sameReply (raw : Raw) : reply wide raw = reply narrow raw := by
  rw [show wide = narrow from funext fun u => funext (sameWord u)]

example : reply narrow (.litInt 0) = 100 := by decide
example : reply narrow (.add (.litInt 15) (.litInt 2)) = 317 := by decide
example : reply narrow (.add (.litInt 16) (.litInt 2)) = 0 := by decide
example : reply narrow (.litBool true) = 0 := by decide
example : reply narrow (.litInt (-1)) = 3 := by decide

end SessionReplyEncoding
