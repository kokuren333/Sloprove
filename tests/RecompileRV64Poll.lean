import AxiomProofs.RecompileRV64Poll

open Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.Wasm (Bytes)

namespace RecompileRV64PollTests

private def src := "1:i32:x<7".toUTF8.data.toList
private def clean := [fixture (-8), fixture 6, fixture 7, fixture 8]
private def veto := [{fixture (-8) with veto := true}, fixture 6, fixture 7, fixture 8]
private def prices : Prices := ⟨4,10,2,8,2,5⟩
private def singles := src.map fun b => [b]
private def exact := List.replicate 3 [] ++ singles
private def excess := [] :: exact

-- Interleave empty polls anywhere, including after the last data byte.
private def interleave : Nat → Bytes → List (List Bytes)
  | 0, bs => [bs.map fun b => [b]]
  | n+1, [] => [List.replicate (n+1) []]
  | n+1, b :: bs =>
    (interleave n (b :: bs)).map ([] :: ·) ++ (interleave (n+1) bs).map ([b] :: ·)

private def fresh : Intake → Bool
  | .collecting 12 _ (.pending [] _) => true
  | _ => false

-- Submitted polls include caller-side discard. Expiry skips preflight.
private def charge (xs : List Bytes) (denied : Bool) : Nat :=
  let (seen, preflight) := match polls beginFrame xs with
    | .expired r => (r.inspected, 0)
    | .collecting _ _ .overflow => (10, 0)
    | .collecting _ _ r => (r.inspected, 12)
  xs.length + seen + 1 + preflight + denied.toNat

private def fixed (q : Request) : Result :=
  if q.veto then reference q else exec target 1 (word q.input.toInt) q.scratch

private def fixedCharge (qs : List Request) : Nat :=
  prices.setup + (qs.map fun q =>
    prices.dispatch + if q.veto then 2 * prices.wordCost + prices.recovery else prices.wordCost).sum

private def view (r : Report) := (r.next.count, r.work, r.rollback, r.result, r.block)

private def checkBatch (s : State) (xs : List Bytes) (recover : Bool)
    (rs : List Report) : IO Unit := do
  let qs := if recover then veto else clean
  let (_,some direct) := replay s src qs | throw (IO.userError "reference refused")
  let obs := rs.map (fun r => observe false r.result)
  unless rs.map view == direct.map view && obs == qs.map (fun q => observe false (fixed q)) &&
      obs == [some (1,0,0), some (1,0,0), some (0,0,0), some (0,0,0)] &&
      Schedule.alerts obs == some 2 && rs.map (·.rollback) == [recover,false,false,false] do
    throw (IO.userError "observation, selector work or rollback")
  let common := charge xs false
  unless common == 34 && common + prices.total rs == (if recover then 123 else 108) &&
      common + fixedCharge qs == (if recover then 101 else 86) do
    throw (IO.userError "admission or execution price")

private def checkRefusal (hot : State) (xs : List Bytes) (qs : List Request) : IO Unit := do
  let (i,t,none) := pollReplay hot xs qs | throw (IO.userError "published on refusal")
  unless fresh i && t.ready do throw (IO.userError "lost incumbent or stale bytes")
  let (j,u,some rs) := retire (polls i exact) t veto | throw (IO.userError "recovery refused")
  unless fresh j && u.ready do throw (IO.userError "recovery state")
  checkBatch t exact true rs

def run : IO Unit := do
  let (i,hot,some cold) := pollReplay .cold exact clean | throw (IO.userError "exact limit")
  unless fresh i && hot.ready && src == encode 7 do throw (IO.userError "initial state")
  checkBatch .cold exact false cold
  let ok := interleave 3 src
  let bad := interleave 4 src
  unless ok.length == 220 && bad.length == 715 && ok.eraseDups.length == 220 &&
      bad.eraseDups.length == 715 do throw (IO.userError "placement coverage")
  for xs in ok do
    let .collecting 0 _ r := xs.foldl poll beginFrame | throw (IO.userError "poll balance")
    let (_,t,some rs) := pollReplay .cold xs clean | throw (IO.userError "premature expiry")
    unless xs.flatten == src && r.inspected == 9 && t.ready do throw (IO.userError "byte state")
    checkBatch .cold xs false rs
  for xs in bad do
    let .expired r := xs.foldl poll beginFrame | throw (IO.userError "missed expiry")
    let seen := if xs.getLast? == some [] then 9 else 8
    unless xs.length == 13 && xs.flatten == src && r.inspected == seen &&
        charge xs true == 15 + seen do throw (IO.userError "excess poll consumed data")
    checkRefusal hot xs clean
  for xs in [[], List.replicate 12 [], List.replicate 13 [] ++ [src],
      excess ++ List.replicate 1024 src, [src, [0]], [src.dropLast],
      ["1:i32:x<8".toUTF8.data.toList]] do
    checkRefusal hot xs clean
  let q := fixture 6
  for last in [{q with live := true}, {q with fuel := 1}, {q with source := original.dropLast},
      {q with offer := some ([0x13,0x25,0x85,0],1)}] do
    checkRefusal hot exact (clean ++ [last])
  let (t,[some first,none,some last]) := runFrames beginFrame .cold
    [(exact,clean),(excess,clean),(exact,veto)] | throw (IO.userError "history")
  checkBatch .cold exact false first
  checkBatch hot exact true last
  let common := charge exact false + charge excess true + charge exact false
  unless t.ready && common + prices.total first + prices.total last == 254 &&
      common + fixedCharge clean + fixedCharge veto == 210 do throw (IO.userError "history cost")
  IO.println "220 accepted, 715 expired, 11 other refusals. All refusals recovered with one rollback."
  IO.println "Clean / expired / veto: adaptive 108 + 23 + 123 = 254, fixed 86 + 23 + 101 = 210."

end RecompileRV64PollTests

def main := RecompileRV64PollTests.run
