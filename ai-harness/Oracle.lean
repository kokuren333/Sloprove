import runtime.Emit

open Recompile Recompile.RV64

-- Exercise the pinned entry point and its decision function on new inputs.
#eval main ["--decisions"]
#eval show IO Unit from do
  for live in [false, true] do
    for fuel in [5, 9, 12, 17] do
      IO.println s!"{live} {fuel} {decision live fuel}"
  IO.println s!"true 1 {decision true 1}"

-- The baseline prompt already discloses dead/1. Keep it out of scoring.
#guard decision false 1 == "refuse"
#guard reference == [0x93, 5, 0x70, 0, 0x33, 0x25, 0xb5, 0]
#guard candidate == [0x13, 0x25, 0x75, 0]
#guard (recompile (reference ++ [0]) false 2).isNone
#guard (approveText "COUNT_LT 8").isNone
#guard Mask.fromBits spec.bits == some spec

-- Signed i32 inputs at fresh entry. The pair writes a1, the single preserves it.
#eval show IO Unit from do
  let some (dst, 1) := recompile reference false 2 | throw (IO.userError "no compact block")
  for x in ([-2147483648, -1, 0, 6, 7, 8, 2147483647] : List Int) do
    let some (a, 7, 0) := exec reference 2 (word x) 100 | throw (IO.userError "pair")
    let some (b, 100, 0) := exec dst 1 (word x) 100 | throw (IO.userError "single")
    IO.println s!"sample {x} {a.toNat} {b.toNat}"
