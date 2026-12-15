import AxiomProofs.RecompileRV64Frame

open Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.Wasm (Bytes)

namespace RecompileRV64FrameTests

private def src := "1:i32:x<7".toUTF8.data.toList
private def clean := [fixture (-8), fixture 6, fixture 7, fixture 8]
private def veto := [{fixture (-8) with veto := true}, fixture 6, fixture 7, fixture 8]
private def prices : Prices := ⟨4,10,2,8,2,5⟩

-- Split or join at each internal gap.
private def partitions : Bytes → List (List Bytes)
  | [] => [[]]
  | b :: bs => (partitions bs).flatMap fun
    | [] => [[[b]]]
    | h :: t => [[b] :: h :: t, (b :: h) :: t]

private def view (r : Report) :=
  (r.next.count, r.work, r.rollback, r.result, r.block)

private def hot := (replay .cold src clean).1

#guard src == encode 7 && hot.ready &&
  (framedReplay hot [[], src, []] clean).2.2.isSome &&
  (framedReplay hot [src, [], [0], src] clean).2.2.isNone &&
  (framedReplay hot [] clean).2.2.isNone

#guard
  let q := fixture 6
  [{q with live := true}, {q with fuel := 1}, {q with source := original.dropLast},
   {q with offer := some ([0x13,0x25,0x85,0],1)}].all fun bad =>
    let (r,t,rs) := framedReplay hot [src.take 8, src.drop 8] (clean ++ [bad])
    r.inspected == 0 && t.ready && rs.isNone

-- Prevalidated fixed single under the same preflight. A veto uses the pair once.
private def fixed (q : Request) : Result :=
  if q.veto then reference q else exec target 1 (word q.input.toInt) q.scratch

-- Charge submitted events even if already discarded. The caller supplies the end.
private def admissionCost (events : Nat) (pending : Receiver) (denied : Bool) :=
  let preflight := match pending with
    | .overflow => 0
    | .pending .. => 12
  events + pending.inspected + 1 + preflight + denied.toNat

private def checkTrace (start : Receiver) (state : State) (chunks : List Bytes)
    (recover : Bool) : IO Unit := do
  let qs := if recover then veto else clean
  let pending := receive start chunks
  let (r,t,some rs) := finish pending state qs | throw (IO.userError "missing trace")
  let (_,_,some framed) := framedReplay state chunks qs | throw (IO.userError "adapter")
  let (u,some direct) := replay state src qs | throw (IO.userError "direct replay")
  let obs := rs.map (fun x => observe false x.result)
  unless r.inspected == 0 && t.ready && t.count == u.count &&
      rs.map view == direct.map view && rs.map view == framed.map view &&
      obs == qs.map (fun q => observe false (fixed q)) &&
      obs == [some (1,0,0),some (1,0,0),some (0,0,0),some (0,0,0)] &&
      Schedule.alerts obs == some 2 && rs.map (·.rollback) == [recover,false,false,false] do
    throw (IO.userError "framed observation or recovery")
  let common := admissionCost chunks.length pending false
  let fixedCost := prices.setup + (qs.map fun q =>
    prices.dispatch + if q.veto then 2 * prices.wordCost + prices.recovery else prices.wordCost).sum
  unless pending.inspected == 9 && common == chunks.length + 22 &&
      common + prices.total rs == chunks.length + (if recover then 111 else 96) &&
      common + fixedCost == chunks.length + (if recover then 89 else 74) do
    throw (IO.userError "modeled charges")

def run : IO Unit := do
  let cases := partitions src
  unless cases.length == 256 && cases.eraseDups.length == 256 do
    throw (IO.userError "partition coverage")
  for chunks in cases do
    unless chunks.flatten == src && chunks.all (fun b => !b.isEmpty) do
      throw (IO.userError "partition")
    checkTrace reset .cold chunks false
    let wrong := chunks.map (fun bs => bs.map (fun b => if b == 55 then 56 else b))
    let early := chunks.map (fun bs => bs.filter (· != 55))
    let long := chunks ++ [List.replicate 1024 65, src]
    for (bad,n,extra) in [(chunks ++ [[0]],10,13), (wrong,9,23), (early,8,22), (long,10,14)] do
      let pending := receive reset bad
      let (r,t,none) := finish pending hot clean | throw (IO.userError "published on refusal")
      unless pending.inspected == n && r.inspected == 0 && t.ready &&
          admissionCost bad.length pending true == chunks.length + extra do
        throw (IO.userError "lost incumbent or incorrect byte count")
      checkTrace r t chunks true
  IO.println "256 partitions, 1024 refusals and veto recoveries, two alerts per accepted batch"

end RecompileRV64FrameTests

def main := RecompileRV64FrameTests.run
