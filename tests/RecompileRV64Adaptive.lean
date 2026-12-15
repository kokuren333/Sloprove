import AxiomProofs.RecompileRV64Adaptive

open Recompile Recompile.RV64.Adaptive

namespace RecompileRV64AdaptiveTests

example : original = [0x93,0x05,0x70,0,0x33,0x25,0xb5,0] := rfl
example : target = [0x13,0x25,0x75,0] := rfl

private def q := fixture 7
private def hot := (step .warm q).next
private def noCredit := { q with checkCredit := false }
private def veto := { q with veto := true }
private def calls := [fixture (-1), fixture 6, q, fixture 8]
private def prices : Prices := ⟨4,10,2,8,2,5⟩

-- Even at x = 6 these two cutoffs agree on a0. Check exact bytes.
private def wrong : Mask := ⟨8,rfl⟩
private def mismatches : List Request :=
  let a := fixture 6
  [{ a with live := true }, { a with offer := none },
   { a with offer := some (target.dropLast,1) },
   { a with offer := some (target ++ [0],1) },
   { a with offer := some (RV64.emit wrong .single,1) },
   { a with offer := some (target,0) }, { a with offer := some (target,2) }]

private def unsupported : List Request :=
  [{ q with fuel := 1 }, { q with fuel := 3 }, { q with source := original.dropLast },
   { q with source := original ++ [0] }, { q with source := RV64.emit wrong .pair }]

#guard [State.cold, .warm, hot].all fun s =>
  (mismatches.all fun a =>
    let r := step s a
    r.next.count == 0 && r.work == .skip && r.result == some (1,7,0)) &&
  (unsupported.all fun a =>
    let r := step s a
    r.next.count == 0 && r.work == .skip && r.result.isNone)

#guard (step .warm noCredit).work == .skip && (step .warm noCredit).result == some (0,7,0)
#guard (step hot noCredit).work == .reuse && (step hot noCredit).result == some (0,100,0)
#guard (step hot {q with scratch := 23}).result == some (0,23,0)
#guard (step hot {q with scratch := 23, live := true}).result == some (0,7,0)
#guard (step .warm veto).rollback && (step .warm veto).work == .check
#guard (step hot veto).rollback && (step hot veto).work == .reuse
#guard (trace .warm [veto,q,q,veto,q]).map (·.next.count) == [0,1,2,0,1]
#guard (trace .cold calls).map (·.work) == [.skip,.check,.reuse,.reuse]
#guard (trace .cold calls).map (·.result) ==
  [some (1,7,0), some (1,100,0), some (0,100,0), some (0,100,0)]
#guard prices.total (trace .cold (calls.take 3)) == 60 && prices.baseline (calls.take 3) == 60
#guard prices.total (trace .cold calls) == 74 && prices.baseline calls == 80
#guard prices.total (trace .cold (calls.take 3 ++ [{fixture 8 with veto := true}])) == 89
#guard prices.total (trace .warm [veto]) == 39

def run : IO Unit := do
  let some code := AxiomVM.compile mask.source | throw (IO.userError "compile")
  let bits := AxiomVM.encodeCode code
  let some lifted := Mask.fromBits bits | throw (IO.userError "lift")
  unless RV64.emit lifted .pair == original do throw (IO.userError "source")
  let mut state := State.cold
  let stream := calls ++ [fixture 2147483648, fixture 2147483647,
    {q with live := true}, q, veto, q, q, veto, q]
  unless prices.total (trace .cold stream) == 274 && prices.baseline stream == 260 do
    throw (IO.userError "mixed trace accounting")
  for request in stream do
    let x := request.input.toInt
    let r := step state request
    let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x] bits
      | throw (IO.userError "VM")
    let expected : Int := if x < 7 then 1 else 0
    unless y == expected && reference request == some (RV64.word expected,7,0) &&
        r.result == some (RV64.word expected, if r.next.ready then 100 else 7, 0) do
      throw (IO.userError "fresh-call mismatch")
    state := r.next
    let some (block,fuel) := r.block | throw (IO.userError "block")
    let some (a,t,k) := r.result | throw (IO.userError "registers")
    IO.println s!"[{x},{block},{fuel},{a.toNat},{t.toNat},{k},{state.count},{r.rollback}]"

end RecompileRV64AdaptiveTests

def main : IO Unit := RecompileRV64AdaptiveTests.run
