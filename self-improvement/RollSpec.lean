import Roll

open Recompile.RV64

namespace Alerts.Roll

/-- Each attempted position has an independent signed count. The probe
is indexed by position, including when two requests name the same frame. -/
def expectedEvents (xs : List Reg) (seed : Seed) (probe : Nat → Nat) :
    List Request → List Attempt
  | [] => []
  | (p, d, clear) :: rest =>
    let n := count (frame xs p)
    let checked := some (p, n)
    let first := if probe 0 = 0 then n else n ^^^ 1
    let retry := if probe 0 = 0 then none else some (n, if probe 0 = 2 then n ^^^ 1 else n)
    let used := stride (if clear then none else seed) p d
    ⟨(p, d, clear), used, n, first, retry, if probe 0 = 2 then none else checked⟩ ::
      expectedEvents xs checked (fun i => probe (i+1)) rest

/-- A double fault consumes one more request than it publishes. This
specification assumes a double fault names an existing request. -/
def expectedTrace (xs : List Reg) (prior : List Nat) (seed : Seed)
    (fault flips : Nat) (jobs : List Request) : Trace :=
  let probe := fun i => if i = fault then flips else 0
  let counts := fun job : Request => count (frame xs job.1)
  if flips = 2 then
    ⟨expectedEvents xs seed probe (jobs.take (fault+1)), jobs.drop (fault+1),
      ⟨prior ++ (jobs.take fault).map counts, none, true⟩⟩
  else
    ⟨expectedEvents xs seed probe jobs, [],
      ⟨prior ++ jobs.map counts, jobs.foldl (fun _ j => some (j.1, counts j)) seed, false⟩⟩

end Alerts.Roll
