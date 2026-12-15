import AxiomProofs.RecompileRV64Monitor

open Recompile.RV64 Recompile.RV64.Adaptive Recompile.RV64.Predicate
open Recompile.RV64.Predicate.Monitor
open Recompile.Wasm (Bytes)

namespace RecompileRV64MonitorTests

private def src := "1:i32:x<7".toUTF8.data.toList
private def prices : Tariff := ⟨⟨4,10,2,8,2,5⟩,12,2,2,1⟩
private def first := [6,6,6,6,7,7,7,7].map fixture
private def lastHit := [7,7,7,7,6,6,6,6].map fixture
private def misses := [7,7,7,7,7,6,6,6].map fixture

/-- Full evaluation, including the suffix skipped by the monitor. -/
private def oracle (qs : List Request) : IO (Bool × Nat) := do
  let mut hits := 0
  let mut n := 0
  let mut visits := 8
  for q in qs do
    let x := q.input.toInt
    let some (.inl (.ok (.int y))) := AxiomVM.runEncoded 3 6 [.int x] mask.bits
      | throw (IO.userError "VM refusal")
    unless y == (if x < 7 then 1 else 0) && reference q == some (word y,word 7,0) do
      throw (IO.userError "signed comparison")
    hits := hits + y.toNat
    n := n + 1
    if hits == 4 || n - hits == 5 then visits := min visits n
  return (decide (hits ≥ 4), visits)

private def check (s : State) (qs : List Request) : IO (Audit × List Nat) := do
  let (bit, n) ← oracle qs
  let mut costs := []
  let mut adaptive := none
  for p in [Policy.full, .early, .adaptive] do
    let some a := audit p s src qs | throw (IO.userError "refusal")
    let (next, out) := Monitor.run p s src qs
    let calls := if p == .full then 8 else n
    let es := a.events
    unless out == some bit && a.alarm == bit && next.count == a.next.count &&
        es.length == calls && es.map Event.veto == (qs.take calls).map Request.veto &&
        es.all (fun e => !e.veto || e.pair) do
      throw (IO.userError s!"{repr p} observation or prefix")
    let words := (es.map Event.words).sum
    let checks := (es.filter (·.work == .check)).length
    let reuses := (es.filter (·.work == .reuse)).length
    let cost := prices.total p es
    let guards := if p == .full then 0 else min 8 (calls + 1)
    unless cost == 18 + words * 10 + calls * (if p == .adaptive then 3 else 2) +
        5 * (es.filter (·.veto)).length + 8 * checks + 2 * reuses + 2 * guards do
      throw (IO.userError "charge mismatch")
    costs := costs ++ [cost]
    if p == .adaptive then adaptive := some a
  let some a := adaptive | throw (IO.userError "missing selector")
  return (a,costs)

private def refused (s : State) (b : Bytes) (qs : List Request) : IO Unit := do
  for p in [Policy.full, .early, .adaptive] do
    let (t, result) := Monitor.run p s b qs
    unless result.isNone && t.ready && (audit p s b qs).isNone do
      throw (IO.userError "bad tail changed the incumbent")
    let some a := audit .adaptive t src (first.map fun q => {q with checkCredit := false})
      | throw (IO.userError "retry")
    unless a.alarm && a.events.map Event.work == List.replicate 4 .reuse do
      throw (IO.userError "lost certificate")

def run : IO Unit := do
  let mut state := State.cold
  for (qs,bit,n,expected) in [(first,true,4,[114,76,102]), (lastHit,true,8,[114,130,154]),
      (misses,false,5,[114,90,105])] do
    let (a,costs) ← check state qs
    unless a.alarm == bit && a.events.length == n && costs == expected && a.next.ready do
      throw (IO.userError s!"changing stream {costs}")
    IO.println s!"alarm={bit} calls={n} full/early/adaptive={costs}"
    state := a.next
  let q := fixture 7
  for bad in [{q with live := true}, {q with source := original.dropLast}, {q with fuel := 1},
      {q with fuel := 3}, {q with offer := none}, {q with offer := some (target,0)},
      {q with offer := some (target.dropLast,1)}, {q with offer := some ([0x13,0x25,0x85,0],1)}] do
    refused state src (first.set 7 bad)
  refused state "1:i32:x<8".toUTF8.data.toList first
  refused state (src ++ [0]) first
  refused state src first.dropLast
  refused state src (q :: first)
  let (v,costs) ← check state (first.set 3 {fixture 6 with veto := true})
  unless v.next.count == 0 && v.events.map Event.words == [1,1,1,2] &&
      v.events.map Event.work == List.replicate 4 .reuse && costs == [129,91,103] do
    throw (IO.userError s!"terminal veto {costs}")
  let (u,_) ← check v.next (first.map fun r => {r with checkCredit := false})
  unless u.next.count == 1 && u.events.all (fun e => e.pair && e.work == .skip) do
    throw (IO.userError "unauthorized validation")
  let (w,_) ← check u.next (first.set 0 {fixture 6 with veto := true})
  unless w.events.map Event.work == [.check,.skip,.check,.reuse] && w.next.ready do
    throw (IO.userError "validation veto")
  let (z,tailCosts) ← check state (first.set 7 {q with veto := true})
  unless z.next.ready && tailCosts == [129,76,88] do throw (IO.userError "suffix effect")
  let _ ← check state ([2147483648,2147483647,-1,7,0,8,6,7].map fixture)
  for bits in [:256] do
    let qs := (List.range 8).map fun i => fixture (if bits.testBit i then 6 else 7)
    let _ ← check .cold qs
  IO.println "256 patterns, signed boundaries, 12 refusals with retry, veto and credit checks passed."

end RecompileRV64MonitorTests

def main := RecompileRV64MonitorTests.run
