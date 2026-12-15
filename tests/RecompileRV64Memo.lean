import AxiomProofs.RecompileRV64Memo

open Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.Wasm (Bytes)

namespace RecompileRV64MemoTests

private def src := "1:i32:x<7".toUTF8.data.toList
private def calls := ([6,6,7,7,-1,-1,6,6] : List (BitVec 32)).map fixture
private def prices : MemoPrices := ⟨⟨4,10,2,8,2,5⟩,12,3,2,1⟩

private def fixed (q : Request) : Result :=
  observe false (if q.veto then reference q else exec target 1 (word q.input.toInt) q.scratch)

private def check (m : Memo) (qs : List Request) (routes : List Route)
    (cost fixedCost : Nat) : IO Memo := do
  let (last,some es) := memoReplay m src qs | throw (IO.userError "unexpected refusal")
  let some expr := checkIntent src | throw (IO.userError "intent")
  let obs := es.map MemoEvent.result
  unless es.map MemoEvent.route == routes && es.map MemoEvent.veto == qs.map Request.veto &&
      obs == qs.map fixed && obs == qs.map (fun q => observe false (reference q)) &&
      prices.total es == cost && prices.fixed es == fixedCost do
    throw (IO.userError s!"routes {repr (es.map MemoEvent.route)}, costs {prices.total es}/{prices.fixed es}")
  for q in qs, r in obs do
    let x := q.input.toInt
    let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x] mask.bits
      | throw (IO.userError "VM")
    unless expr.eval (.cons x .nil) == decide (x < 7) &&
        y == (if x < 7 then 1 else 0) && r == some (word y,0,0) do
      throw (IO.userError "typed or machine result")
  return last

private def eight (veto : Bool) : IO Memo := do
  let qs := if veto then calls.set 1 {fixture 6 with veto := true} else calls
  let t ← check .empty qs [.single,if veto then .pair else .hit,.single,.hit,.single,.hit,.single,.hit]
    (if veto then 152 else 118) (if veto then 127 else 112)
  let (_,some es) := memoReplay .empty src qs | throw (IO.userError "replay")
  let obs := es.map MemoEvent.result
  let bits := obs.map fun r => r.map (fun a => a.1.toNat)
  unless bits == [1,1,0,0,1,1,1,1].map some && Schedule.alerts obs == some 6 &&
      es.map MemoEvent.work == [.check,if veto then .reuse else .skip,
        if veto then .check else .reuse,.skip,.reuse,.skip,.reuse,.skip] &&
      (es.map MemoEvent.words).sum == (if veto then 6 else 4) do
    throw (IO.userError "count, work or recovery")
  IO.println s!"veto={veto} bits={bits.map (·.getD 2)} count=6 memo={prices.total es} fixed={prices.fixed es}"
  return t

private def refused (m : Memo) (b : Bytes) (qs : List Request) : IO Unit := do
  let (t,none) := memoReplay m b qs | throw (IO.userError "partial publication")
  let (u,some [e]) := memoReplay t src [{fixture 6 with scratch := 17, checkCredit := false}]
    | throw (IO.userError "retry")
  unless u.selector.ready && e.route == .hit && e.result == some (1,0,0) do
    throw (IO.userError "lost incumbent")

def run : IO Unit := do
  let m ← eight false
  let _ ← eight true
  let q := fixture 6
  for bad in [{q with live := true}, {q with source := original.dropLast},
      {q with fuel := 1}, {q with fuel := 3}, {q with offer := none},
      {q with offer := some (target,2)}, {q with offer := some (target.dropLast,1)},
      {q with offer := some ([0x13,0x25,0x85,0],1)}] do
    refused m src [fixture 7, bad]
  refused m ("1:i32:x<8".toUTF8.data.toList) [q]
  refused m (src ++ [0]) [q]
  refused m src []
  refused m src (q :: calls)
  -- A veto on the cached key must clear it. An unfunded miss cannot refill.
  let (u,some [v]) := memoReplay m src [{q with veto := true}] | throw (IO.userError "veto")
  unless !u.selector.ready && v.route == .pair && v.veto && v.result == some (1,0,0) do
    throw (IO.userError "invalidation")
  let t ← check u [{q with checkCredit := false},q,q] [.pair,.single,.hit] 71 52
  -- Same low byte, different result. Replace even for equal output bits.
  let _ ← check t [fixture 262, fixture 7, fixture 262] [.single,.single,.single] 73 52
  let _ ← check .empty [fixture 2147483648,fixture 2147483647] [.single,.single] 60 40
  let _ ← check .empty (List.replicate 8 q) (.single :: List.replicate 7 .hit) 76 112
  let (_,some same) := memoReplay .empty src (List.replicate 8 q) | throw (IO.userError "repeat")
  unless {prices with lookup := 10}.total same == 132 do throw (IO.userError "lookup floor")
  let _ ← check .empty [q,q,q,fixture 7,fixture 7,fixture 7,q,q]
    [.single,.hit,.hit,.single,.hit,.hit,.single,.hit] 104 112
  let _ ← check .empty ([q,fixture 7] ++ [q,fixture 7] ++ [q,fixture 7] ++ [q,fixture 7])
    (List.replicate 8 .single) 174 112
  IO.println "12 whole-batch refusals recovered. Alternating 174, five hits 104, seven hits 76 versus fixed 112."

end RecompileRV64MemoTests

def main := RecompileRV64MemoTests.run
