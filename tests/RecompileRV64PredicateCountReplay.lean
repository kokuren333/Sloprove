import AxiomProofs.RecompileRV64PredicateCountReplay

open Recompile.Wasm (Bytes)
open Recompile.RV64 Recompile.RV64.Predicate Recompile.RV64.Predicate.CountReplay
open Recompile.RV64.Adaptive Recompile.RV64.Adaptive.Rolling
open Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

namespace RecompileRV64PredicateCountReplayTests

private def proposal : Bytes := "1:i32:x<7".toUTF8.data.toList
private def inputs : List Int := [-8,6,7,8,-1,0,9,10,6,7,-2147483648,2147483647,6,-1]
private def frame (i : Nat) : Frame :=
  let x := fun j => BitVec.ofInt 32 (inputs[i+j]?.getD 0)
  ⟨⟨1,i.toUInt16,[x 0,x 1,x 2,x 3,x 4,x 5,x 6],fixture (x 7),rfl⟩,none,none⟩

private def prices : CountReplay.Prices := ⟨⟨⟨⟨4,10,2,8,2,5⟩,3,10,4,3,1⟩,5,16,2,3⟩,12,3⟩
private def key (s : Option Cache) :=
  s.map fun c => (c.stream,c.cursor,c.overlap,c.bits,c.count,c.selector.count)

private def batch (f : Frame) : Batch := ⟨1,128,[frame 0,frame 2,f,frame 6]⟩
private def fails : Frame := { frame 4 with first := some 5, second := some 0 }
private def before (m : Mode) :=
  (CountReplay.replay m none proposal ⟨1,64,[frame 0,frame 2]⟩).slot

private def denied (b : Bytes) (job : Batch) : Bool :=
  let s := before .adaptive
  match CountReplay.replay .adaptive s b job with
  | .denied t => s.isSome && key t == key s
  | .executed _ => false

#guard
  let job := batch fails
  denied "1:i32:x<8".toUTF8.data.toList job && denied (proposal ++ [0]) job &&
    denied proposal { job with revision := 0 } && denied proposal { job with bodyBudget := 127 } &&
    denied proposal ⟨1,0,[]⟩ && denied proposal ⟨1,544,List.replicate 17 (frame 0)⟩

-- Even the fourth frame, unreachable after double failure, must pass preflight.
#guard
  let w := (frame 6).window
  let q := w.last
  [{q with source := original.dropLast},{q with live := true},{q with fuel := 1},
    {q with offer := none},{q with offer := some (target,2)},
    {q with offer := some ([0x13,0x25,0x85,0],1)},
    {q with offer := some (target ++ [0],1)}].all fun bad =>
      denied proposal ⟨1,128,[frame 0,frame 2,fails,⟨{w with last := bad},none,none⟩]⟩

private def veto : Frame :=
  let w := (frame 4).window
  { window := { w with last := { w.last with veto := true } } }

def check (blocks : Bool) : IO Unit := do
  let some e := checkIntent proposal | throw (IO.userError "intent")
  let some p := build proposal | throw (IO.userError "build")
  unless emit p .pair == [0x93,5,0x70,0,0x33,0x25,0xb5,0] &&
      emit p .single == [0x13,0x25,0x75,0] &&
      recompile (emit p .pair) false 2 == some (emit p .single,1) do
    throw (IO.userError "artifact")
  let mut ns := []
  for i in [0,2,4,6] do
    let mut n := 0
    for x in (inputs.drop i).take 8 do
      let some (.inl (.ok (.int v))) := AxiomVM.runEncoded 3 6 [.int x] p.bits
        | throw (IO.userError "VM")
      unless v == (if x ≤ 6 then 1 else 0) && e.eval (.cons x .nil) == (v == 1) do
        throw (IO.userError "signed oracle")
      n := n + v.toNat
    ns := ns ++ [n]
  unless ns == [4,3,4,4] do throw (IO.userError "windows")
  let .executed full := CountReplay.replay .adaptive none proposal
      ⟨1,512,List.replicate 16 (frame 0)⟩ | throw (IO.userError "exact limit")
  unless full.published == List.replicate 16 4 do throw (IO.userError "capacity")
  let .denied saved := CountReplay.replay .adaptive (before .adaptive) (proposal ++ [0]) (batch fails)
    | throw (IO.userError "suffix")
  let .executed resumed := CountReplay.replay .adaptive saved proposal ⟨1,32,[frame 4]⟩
    | throw (IO.userError "resume")
  unless resumed.published == [4] &&
      (resumed.rows.filterMap id).flatMap (fun a => a.reports.map Report.work) == [.reuse,.reuse] do
    throw (IO.userError "lost selector")
  for (label,f) in [("clean",frame 4),("retry",{fails with second := none}),
      ("veto",veto),("stop",fails)] do
    let job := batch f
    let stop := label == "stop"
    let retry := label != "clean"
    let totals := if stop then [863,677,539,547] else if retry then [1078,834,622,638]
      else [884,634,422,430]
    for m in [Mode.pair,.compact,.rolling,.adaptive], cost in totals do
      let .executed r := CountReplay.replay m none proposal job | throw (IO.userError "admission")
      let rows := r.rows.filterMap id
      let some third := rows[2]? | throw (IO.userError "missing trial")
      let reports := rows.flatMap Attempt.reports
      unless charge prices m job r == cost do throw (IO.userError "cost")
      unless r.stopped == stop && rows.length == (if stop then 3 else 4) &&
          r.published == ns.take (if stop then 2 else 4) &&
          third.first == some (if f.first.isSome then 5 else 4) &&
          third.second == (if stop then some 0 else if retry then some 4 else none) &&
          rows.countP (·.second.isSome) == retry.toNat &&
          third.shifted == (if m.slides then 2 else 0) &&
          (!retry || (third.reports.drop (third.reports.length - 8)).map Report.block ==
            List.replicate 8 (some (original,2))) &&
          (!stop || (third.install.isNone && key r.slot == key (before m))) do
        throw (IO.userError "retry or publication")
      for a in rows, i in [0,2,4,6] do
        let w := (inputs.drop i).take 8
        let xs := (if a.shifted == 0 then w else w.drop (8-a.shifted)) ++
          (if a.second.isSome then w else [])
        unless xs.length == a.reports.length do throw (IO.userError "calls")
        for x in xs, z in a.reports do
          let some (code,fuel) := z.block | throw (IO.userError "block")
          let some (v,t,k) := z.result | throw (IO.userError "registers")
          unless v.toNat == (if x ≤ 6 then 1 else 0) && k == 0 &&
              t.toNat == (if fuel == 1 then 100 else 7) do throw (IO.userError "result")
          if blocks && stop && m == .adaptive then
            IO.println s!"[{x},{code},{fuel},{v.toNat},{t.toNat},{k}]"
      if !blocks then
        IO.println s!"{label} {repr m} {r.published} {reports.length} {Schedule.words reports} {charge prices m job r}"

end RecompileRV64PredicateCountReplayTests

def main (args : List String) := RecompileRV64PredicateCountReplayTests.check (args == ["blocks"])
