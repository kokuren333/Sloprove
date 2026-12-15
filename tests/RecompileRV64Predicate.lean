import AxiomProofs.RecompileRV64Predicate

open Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.Wasm (Bytes)

namespace RecompileRV64PredicateTests

private def ascii (s : String) : Bytes := s.toUTF8.data.toList
private def proposal := ascii "1:i32:x<7"
private def calls := [fixture (-8), fixture 6, fixture 7, fixture 8]
private def hot := (replay .cold proposal calls).1
private def recovery := [{fixture (-8) with veto := true}, fixture 6, fixture 7, fixture 8]
private def prices : Prices := ⟨4,10,2,8,2,5⟩

#guard encode 7 == proposal && hot.ready
#guard (decode (ascii "1:i32:x<8")) == some (.lt (.var 0) (.litInt 8))
#guard (checkIntent (ascii "1:i32:x<8")).isNone
#guard (List.finRange 10).all fun d =>
  decode (encode d) == some (raw d) && (build (encode d)).isSome == (d == 7)

private def badSources : List Bytes :=
  (["", "0:i32:x<7", "2:i32:x<7", "1:i64:x<7", "1:u32:x<7", "1:i32:y<7",
    "1:i32:x>7", "1:i32:x<", "1:i32:x<07", "1:i32:x<8", "1:i32:x<7\n",
    "1:i32:x</", "1:i32:x<:", "1:i32:x<７"].map ascii) ++
  [proposal ++ [0], proposal ++ List.replicate 1024 65, proposal.dropLast ++ [255]]

private def badCalls : List Request :=
  let q := fixture 6
  [{q with live := true}, {q with fuel := 1}, {q with fuel := 3},
   {q with source := original.dropLast}, {q with offer := none},
   {q with offer := some (target, 2)}, {q with offer := some (target ++ [0], 1)},
   {q with offer := some ([0x13,0x25,0x85,0], 1)}]

private def refused (s : State) (b : Bytes) (qs : List Request) : Bool :=
  let (t,rs) := replay s b qs
  t.count == s.count && rs.isNone

#guard [State.cold, .warm, hot].all fun s =>
  (badSources.all fun b => refused s b calls) &&
  (badCalls.all fun q => refused s proposal (calls ++ [q])) &&
  refused s proposal [] && refused s proposal (List.replicate 9 (fixture 6))

#guard ready proposal (calls ++ calls)
#guard ((replay .warm proposal [{fixture 7 with checkCredit := false}]).2.map
  fun rs => rs.map (·.work)) == some [.skip]
#guard ((replay .cold proposal [fixture 2147483648,fixture 2147483647]).2.map
  fun rs => rs.map (·.result)) == some [some (1,7,0),some (0,100,0)]

private def check (s : State) (qs : List Request) (recover : Bool) : IO State := do
  let (t,some rs) := replay s proposal qs | throw (IO.userError "refused")
  let some e := checkIntent proposal | throw (IO.userError "predicate")
  let some p := build proposal | throw (IO.userError "mask")
  let expected := if recover then [Work.reuse,.skip,.check,.reuse] else [.skip,.check,.reuse,.reuse]
  unless rs.length == 4 && rs.map (·.work) == expected &&
      rs.map (·.rollback) == [recover,false,false,false] &&
      Schedule.alerts (rs.map (·.result)) == some 2 &&
      Schedule.words rs == (if recover then 6 else 5) &&
      prices.baseline qs == 80 && prices.total rs == (if recover then 89 else 74) do
    throw (IO.userError "trace")
  for q in qs, r in rs, y in [1,1,0,0] do
    let x := q.input.toInt
    let some (.inl (.ok (.int v))) := AxiomVM.runEncoded 3 6 [.int x] p.bits
      | throw (IO.userError "VM")
    let some (block,fuel) := r.block | throw (IO.userError "block")
    let some (a,t,k) := r.result | throw (IO.userError "registers")
    unless (e.eval (.cons x .nil) == (y == 1)) && v == Int.ofNat y &&
        a.toNat == y && k == 0 && t == (if r.next.ready then 100 else 7) do
      throw (IO.userError "observation")
    IO.println s!"[{x},{block},{fuel},{a.toNat},{t.toNat},{k},{r.next.count},{r.rollback}]"
  return t

def run : IO Unit := do
  let s ← check .cold calls false
  let (t,none) := replay s (ascii "1:i32:x<8") calls | throw (IO.userError "wrong intent")
  unless t.ready do throw (IO.userError "lost incumbent")
  let u ← check t recovery true
  unless u.ready do throw (IO.userError "recovery")

end RecompileRV64PredicateTests

def main := RecompileRV64PredicateTests.run
