import AxiomProofs.RecompileRV64Recovery

open Recompile.RV64.Adaptive (fixture original target)
open Recompile.RV64.Predicate.Monitor.Probe
open Recompile.RV64.Predicate.Monitor.Probe.Recovery
open AxiomProofs.Recompile.RV64.Predicate.Monitor.Probe.Recovery

namespace RecompileRV64RecoveryTests

private def rates : Rates := ⟨⟨⟨4,10,2,8,2,5⟩,12,2,2,1⟩,16,2,3,1,2⟩

private def batch (xs : List (BitVec 32)) : Batch :=
  ⟨"1:i32:x<7".toUTF8.data.toList, xs.map fixture⟩

private def a := batch [6,6,6,6,7,7,7,7]
private def b := batch [7,7,7,7,6,6,6,6]
private def low := batch [0x80000000,0xFFFFFFFF,6,7,7,7,7,0x7FFFFFFF]

private def clean (x : Batch) : Trial := {batch := x}

/-- Hand totals for each control, independent of the event log. -/
private def compareRuns (xs : List Trial) (bits : List Bool) (retryCount faultCount : Nat)
    (selected early full : Nat) : IO Unit := do
  for (m,cost) in [(Mode.probe,selected),(.early,early),(.full,full)] do
    let rows := replay m 0 xs
    let os := rows.map Entry.outcome
    let actual := total rates m rows
    unless publications os == bits && (os.map retries).sum == retryCount &&
        (os.map faults).sum == faultCount && actual == cost do
      throw (IO.userError s!"{repr m} outcomes={repr os} cost={actual}")
  IO.println s!"bits={bits.length} retries={retryCount} faults={faultCount} probe={selected} early={early} full={full}"

def check : IO Unit := do
  let pre := [clean b,clean b]
  let once := pre ++ [⟨b,true,false⟩]
  let twice := pre ++ [⟨b,true,true⟩]
  compareRuns once [true,true,true] 1 1 600 627 579
  compareRuns twice [true,true] 1 2 601 628 580
  let ok := Outcome.published true false
  for m in [Mode.probe,.early,.full] do
    let recovered := replay m 0 once
    let prior := replay m 0 pre
    let stopped := replay m 0 (twice ++ [clean low,⟨a,true,true⟩])
    let selector := if m == .probe then 2 else 0
    unless prior.map Entry.after == (if m == .probe then [3,2] else [0,0]) &&
        recovered.map Entry.outcome == [ok,ok,.published true true] &&
        recovered.map Entry.after == (if m == .probe then [3,2,1] else [0,0,0]) &&
        stopped.map Entry.outcome == [ok,ok,.failed] &&
        stopped.map Entry.after == prior.map Entry.after ++ [selector] &&
        stopped.map Entry.before == [0,if m == .probe then 3 else 0,selector] &&
        total rates m stopped == total rates m (replay m 0 twice) do
      throw (IO.userError s!"terminal selector or suffix changed for {repr m}")
  -- A pending retry injection must stay pending on first-pass success.
  compareRuns [⟨b,false,true⟩] [true] 0 0 151 148 132
  unless attempt .probe 0 ⟨b,true,false⟩ == (0,.published true true) &&
      attempt .probe 3 ⟨low,true,false⟩ == (2,.published false true) do
    throw (IO.userError "failed probe armed or signed retry changed")
  -- Counting either negative as unsigned would miss this fourth hit.
  let signed := batch [0x80000000,0xFFFFFFFF,6,7,7,7,7,6]
  let mixed := replay .probe 0 [clean low,⟨signed,true,false⟩,⟨low,true,true⟩,clean a]
  unless mixed.map Entry.outcome == [.published false false,.published true true,.failed] &&
      mixed.map Entry.after == [3,2,2] do
    throw (IO.userError "mixed signed prefix")
  let veto := {a with requests := a.requests.set 3 {fixture 6 with veto := true}}
  compareRuns [⟨veto,true,false⟩] [true] 1 1 293 292 330
  let q := fixture 7
  let bad := [{q with source := original.dropLast}, {q with live := true},
    {q with fuel := 1}, {q with offer := some ([0x13,0x25,0x85,0],1)},
    {q with offer := some (target.dropLast,1)}]
  for d in ([0,1,2,3] : List Counter) do
    for x in (bad.map fun r => {a with requests := a.requests.set 7 r}) ++
        [{a with source := "1:i32:x<8".toUTF8.data.toList}, {a with requests := a.requests ++ [q]}] do
      for m in [Mode.probe,.early,.full] do
        let rows := replay m d [⟨x,true,true⟩,clean b]
        unless rows.map Entry.outcome == [.denied] && rows.map Entry.after == [d] &&
            (rows.map (fun e => faults e.outcome)).sum == 0 &&
            total rates m rows == (if m == .probe then 20 else 19) do
          throw (IO.userError "denial consumed a fault, changed state or ran the suffix")
  let bits := List.replicate 16 true
  compareRuns (List.replicate 8 (clean a) ++ List.replicate 8 (clean b)) bits 0 0 1864 1936 2112
  compareRuns (List.replicate 8 [clean a,clean b]).flatten bits 0 0 2168 1936 2112
  IO.println "Signed false retry, veto, untouched suffix and 84 denials passed."

end RecompileRV64RecoveryTests

def main := RecompileRV64RecoveryTests.check
