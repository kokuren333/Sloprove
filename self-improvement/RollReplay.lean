import RollProof

open Recompile.RV64 Alerts Alerts.Roll

/-- Only internal, bounded fixture data reaches this driver. The stride
is a prediction, checked again against the previous committed offset. -/
def replayWindows (e : Predicate) (plan : Option (List Nat)) (row : String) : IO Unit := do
  let samples :: starts :: flags :: extra := row.splitOn "|" | throw (IO.userError "bad row")
  let some values := (samples.splitOn ",").mapM String.toInt? | throw (IO.userError "samples")
  let some offsets := (starts.splitOn ",").mapM String.toNat? | throw (IO.userError "offsets")
  let some [reset, fault, flips] := (flags.splitOn ",").mapM String.toNat?
    | throw (IO.userError "flags")
  let xs := values.map word
  unless xs.length ≤ 64 && xs.map (·.toInt) == values && 0 < offsets.length &&
      offsets.length ≤ 8 && flips ≤ 2 && (reset == 99 || reset < offsets.length) &&
      (if flips == 0 then fault == 99 else decide (fault < offsets.length)) do
    throw (IO.userError "limits")
  let scratch := fun i : Nat => word i
  let jobs : List Request ← match plan, extra with
    | some slots, [] => do
      let scheduled := requests slots offsets reset
      IO.println s!"HINTS {scheduled.map fun job => job.2.1}"
      pure scheduled
    | none, [hints] => do
      let some strides := (hints.splitOn ",").mapM String.toNat?
        | throw (IO.userError "strides")
      unless offsets.length == strides.length do throw (IO.userError "control length")
      pure ((offsets.zip strides).zipIdx.map fun ((p, d), i) => (p, d, i == reset))
    | _, _ => throw (IO.userError "unexpected hint source")
  unless jobs.all (fun (p, d, _) => p + 8 ≤ xs.length && d ≤ 2) do
    throw (IO.userError "window")
  let some clean := sweep xs scratch none jobs | throw (IO.userError "schedule")
  unless clean == offsets.map (fun p => ((frame xs p).filter (evalTest e)).length) do
    throw (IO.userError "intent")
  let some t := drive xs scratch [] none fault flips jobs | throw (IO.userError "no count")
  unless t.attempts.map Attempt.job ++ t.remaining == jobs do
    throw (IO.userError "request order")
  for a in t.attempts, expected in clean do
    unless a.computed == expected do throw (IO.userError "state drift")
    if a.first != expected && a.retry.isNone then throw (IO.userError "retry")
    let (before, after) := a.retry.getD (99, 99)
    let published := (a.committed.map Prod.snd).getD 99
    IO.println s!"{a.job.1} {a.used} {a.computed} {a.first} {before} {after} {published}"
  let (p, n) := t.state.seed.getD (99, 99)
  IO.println s!"STATE {t.state.published} {t.state.refused} {t.attempts.length} {p} {n}"
  for (start, hint, clear) in t.remaining do
    IO.println s!"PENDING {start} {hint} {clear}"

def main (args : List String) : IO Unit := do
  let source :: mode :: rows := args | throw (IO.userError "no source or mode")
  unless 0 < rows.length && rows.length ≤ 4 do throw (IO.userError "row count")
  let some (e, m) := prepare source | throw (IO.userError "predicate")
  let mut plan := none
  if mode == "synth" then
    -- Five binary bytes followed by EOF. A sixth byte is always an error.
    let input ← IO.getStdin
    let raw := (← input.read 5).data.toList.map UInt8.toNat
    let some slots := decodeSchedule raw | return ← IO.println "REFUSED"
    unless (← input.read 1).isEmpty do return ← IO.println "REFUSED"
    IO.println s!"SCHEDULE {raw} {slots}"
    plan := some slots
  else unless mode == "control" do throw (IO.userError "mode")
  let src := emit m .pair
  let some (dst, 1) := recompile src false 2 | throw (IO.userError "rewrite")
  IO.println s!"BLOCKS {src} {dst}"
  for row in rows do replayWindows e plan row
