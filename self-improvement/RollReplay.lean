import RollProof

open Recompile.RV64 Alerts Alerts.Roll

/-- Only internal, bounded fixture data reaches this driver. The stride
is a prediction, checked again against the previous committed offset. -/
def replayWindows (e : Predicate) (row : String) : IO Unit := do
  let [samples, starts, hints, flags] := row.splitOn "|" | throw (IO.userError "bad row")
  let some values := (samples.splitOn ",").mapM String.toInt? | throw (IO.userError "samples")
  let some offsets := (starts.splitOn ",").mapM String.toNat? | throw (IO.userError "offsets")
  let some strides := (hints.splitOn ",").mapM String.toNat? | throw (IO.userError "strides")
  let some [reset, fault, flips] := (flags.splitOn ",").mapM String.toNat?
    | throw (IO.userError "flags")
  let xs := values.map word
  unless xs.length ≤ 64 && xs.map (·.toInt) == values && offsets.length == strides.length &&
      0 < offsets.length && offsets.length ≤ 8 && flips ≤ 2 do throw (IO.userError "limits")
  let scratch := fun i : Nat => word i
  let jobs : List Request := (offsets.zip strides).zipIdx.map fun ((p, d), i) =>
    (p, d, i == reset)
  unless jobs.all (fun (p, d, _) => p + 8 ≤ xs.length && d ≤ 2) do
    throw (IO.userError "window")
  let some clean := sweep xs scratch none jobs | throw (IO.userError "schedule")
  unless clean == offsets.map (fun p => ((frame xs p).filter (evalTest e)).length) do
    throw (IO.userError "intent")
  let mut state : Result := ⟨[], none, false⟩
  for ((p, d, clear), expected) in jobs.zip clean do
    let i := state.published.length
    let seed := if clear then none else state.seed
    let used := match seed with
      | some (q, _) => if eligible q p d then d else 0
      | none => 0
    let some n := compute xs scratch p d seed | throw (IO.userError "no count")
    unless n == expected do throw (IO.userError "state drift")
    let first := if i == fault && flips > 0 then n ^^^ 1 else n
    let mut retry := none
    if first != count (frame xs p) then
      let some r := run Memo.reference scratch 0 (frame xs p) | throw (IO.userError "retry")
      retry := some (if i == fault && flips == 2 then r ^^^ 1 else r)
    state := finish state.published xs p (some first) retry
    IO.println s!"{p} {used} {n} {first} {retry.getD 99}"
    if state.refused then break
  IO.println s!"{state.published} {state.refused}"

def main (args : List String) : IO Unit := do
  let source :: rows := args | throw (IO.userError "no source")
  let some (e, m) := prepare source | throw (IO.userError "predicate")
  let src := emit m .pair
  let some (dst, 1) := recompile src false 2 | throw (IO.userError "rewrite")
  IO.println s!"BLOCKS {src} {dst}"
  for row in rows do replayWindows e row
