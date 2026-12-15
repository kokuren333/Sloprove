import Proof

open Recompile.RV64 Alerts

/-- Evaluate the proved model on a server-selected vector and fixture. -/
def main (args : List String) : IO Unit := do
  let source :: bits :: rows := args | throw (IO.userError "missing application or plan")
  let some (e, m) := prepare source | IO.println "REFUSED"
  let src := emit m .pair
  let some (dst, 1) := recompile src false 2 | throw (IO.userError "no rewrite")
  IO.println s!"BLOCKS {src} {dst}"
  -- Internal diagnostic only. The host v1 alphabet stays unchanged.
  let memo := bits == "memo"
  let some slots := (if memo then "1" else bits).toList.mapM (fun c =>
    match c with
    | '0' => some Form.pair
    | '1' => some Form.single
    | _ => none) | throw (IO.userError "invalid form")
  if h : 0 < slots.length ∧ slots.length ≤ 8 then
    let p : Plan := ⟨slots, h.1, h.2⟩
    for row in rows do
      let some values := (row.splitOn ",").mapM String.toInt?
        | throw (IO.userError "invalid sample")
      let xs := values.map word
      let some n := run p (fun i => word i) 0 xs | throw (IO.userError "no result")
      unless n == count xs && n == (xs.filter (evalTest e)).length do
        throw (IO.userError "count disagreement")
      if memo then
        let some (a, last, cold) := Memo.scan (fun i => word i) 0 none xs
          | throw (IO.userError "cold scan failed")
        let some (b, _, warm) := Memo.scan (fun i => word i) 0 last xs
          | throw (IO.userError "warm scan failed")
        unless a == n && b == n do throw (IO.userError "cached count disagreement")
        IO.println s!"{n} {cold} {warm}"
      else
        IO.println n
  else
    throw (IO.userError "invalid period")
