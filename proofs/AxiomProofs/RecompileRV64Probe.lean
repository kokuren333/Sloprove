import AxiomLang.RecompileRV64Probe
import AxiomProofs.RecompileRV64Monitor

open Recompile.RV64 hiding step
open Recompile.RV64.Predicate Recompile.RV64.Predicate.Monitor
open Recompile.RV64.Predicate.Monitor.Probe

namespace AxiomProofs.Recompile.RV64.Predicate.Monitor.Probe

theorem step_exact (d : Counter) (x : Batch) :
    (step d x).2 = if acceptBatch x.source x.requests then some (alarm x.requests) else none := by
  rw [← run_exact (policy d) .cold]
  unfold step inspect run
  cases audit (policy d) .cold x.source x.requests <;> rfl

theorem count_exact (d : Counter) (x : Batch) (ok : acceptBatch x.source x.requests = true) :
    ∃ rs n, (Predicate.replay .cold x.source x.requests).2 = some rs ∧
      Adaptive.Schedule.alerts (rs.map (fun r => Adaptive.observe false r.result)) = some n ∧
      (step d x).2 = some (decide (4 ≤ n)) := by
  obtain ⟨rs,n,h,c,e⟩ := exact_count (policy d) .cold ok
  exact ⟨rs,n,h,c, by rw [step_exact, ← run_exact (policy d) .cold, e]⟩

theorem refusal (d : Counter) (x : Batch) :
    step d x = (d, none) ↔ acceptBatch x.source x.requests = false := by
  constructor
  · intro h
    have eq := step_exact d x
    rw [h] at eq
    cases ok : acceptBatch x.source x.requests <;> simp_all
  · intro h
    simp [step, inspect, audit, h]

/-- A published bit requires the very source and fuel that justify
the prevalidated single, even when the tail was skipped. -/
theorem binding {d : Counter} {x : Batch} {bit : Bool} (h : (step d x).2 = some bit) :
    build x.source = some Adaptive.mask ∧
    ∀ q ∈ x.requests, q.source = Adaptive.original ∧ q.live = false ∧ q.fuel.toNat = 2 ∧
      q.offer = some (Adaptive.target,1) ∧
      recompile q.source q.live q.fuel.toNat = some (Adaptive.target,1) := by
  rw [step_exact] at h
  split at h
  · rename_i ok
    obtain ⟨src,_,all⟩ := (admit_iff _ _).mp ok
    have built := build_iff.mpr ⟨src,rfl⟩
    obtain ⟨pair,_,cert,_⟩ := accepted_recompile built
    refine ⟨built, fun q mem => ?_⟩
    obtain ⟨orig,fuel,dead,offer⟩ := all q mem
    exact ⟨orig,dead,fuel,offer,by rw [orig, dead, fuel, ← pair, cert]⟩
  · contradiction

theorem veto_pair (d : Counter) (q : Adaptive.Request) (v : q.veto = true) :
    call (policy d) .cold q =
      (.cold, Adaptive.reference q, ⟨true,true,.skip⟩) := by
  simp [policy, call, v]
  split <;> simp

theorem publication {d : Counter} {x : Batch} {a : Audit} (h : inspect d x = some a) :
    step d x = (advance d a.events.length, some a.alarm) ∧
    4 ≤ a.events.length ∧ a.events.length ≤ 8 ∧ (a.events.map Event.words).sum ≤ 16 ∧
    a.events.map Event.veto = visited (decide (policy d ≠ .full)) 0 x.requests ∧
    ∀ e ∈ a.events, e.pair = e.veto ∧ e.work = .skip := by
  unfold inspect at h
  obtain ⟨lo,hi,_,words,_⟩ := bounds h
  have ok : acceptBatch x.source x.requests = true := by
    cases ha : acceptBatch x.source x.requests <;> simp [audit, ha] at h ⊢
  obtain ⟨a',eq,_,path,events⟩ := audit_sound (policy d) .cold ok
  obtain rfl := Option.some.inj (eq.symm.trans h)
  exact ⟨by simp [step, inspect, eq],lo,hi,words,path,
    fun e he => (events e he).2 (by unfold policy; split <;> decide)⟩

theorem countdown (d : Counter) (x : Batch) (ok : acceptBatch x.source x.requests = true)
    (full : d ≠ 0) : (step d x).1.val = d.val - 1 := by
  obtain ⟨a,h,_⟩ := audit_sound (policy d) .cold ok
  simp [step, inspect, h, advance, full]

theorem trigger (x : Batch) (ok : acceptBatch x.source x.requests = true) :
    (step 0 x).1 = if (visited true 0 x.requests).length = 8 then 3 else 0 := by
  obtain ⟨a,h,_,path,_⟩ := audit_sound .early .cold ok
  have len := congrArg List.length path
  change (a.events.map Event.veto).length = (visited true 0 x.requests).length at len
  rw [List.length_map] at len
  simp [step, inspect, policy, h, advance, len]

/-- After arming, three publications force the next probe. Rejections
can be inserted at any boundary by refusal. -/
theorem mandatory (x y z : Batch)
    (hx : acceptBatch x.source x.requests = true)
    (hy : acceptBatch y.source y.requests = true)
    (hz : acceptBatch z.source z.requests = true) :
    let a := (step 3 x).1
    let b := (step a y).1
    a = 2 ∧ b = 1 ∧ (step b z).1 = 0 := by
  have a : (step 3 x).1 = 2 := Fin.ext (countdown 3 x hx (by decide))
  have b : (step 2 y).1 = 1 := Fin.ext (countdown 2 y hy (by decide))
  have c : (step 1 z).1 = 0 := Fin.ext (countdown 1 z hz (by decide))
  simp [a,b,c]

/-- Offline history only. The counter in each row is the incoming one. -/
abbrev Row := Counter × Batch

def history : Counter → List Batch → List Row
  | _, [] => []
  | d, x :: xs => (d,x) :: history (step d x).1 xs

theorem history_exact (d : Counter) (xs : List Batch) :
    (history d xs).map Prod.snd = xs ∧
    (history d xs).map (fun r => (step r.1 r.2).2) =
      xs.map (fun x => if acceptBatch x.source x.requests then some (alarm x.requests) else none) := by
  induction xs generalizing d with
  | nil => simp [history]
  | cons x xs ih =>
    obtain ⟨same,exactBits⟩ := ih (step d x).1
    simp only [history, List.map_cons, same, exactBits]
    simp [step_exact]

/-- Charge the whole admission allowance even on malformed input. -/
def charge (t : Tariff) (p : Policy) (x : Batch) : Nat :=
  match audit p .cold x.source x.requests with
  | none => t.setup + t.admission
  | some a => t.total p a.events

def chosen (t : Tariff) (r : Row) := charge t (policy r.1) r.2

/-- Offline counterfactual, signed so a bad choice carries forward in full. -/
def credit (t : Tariff) (fixed : Policy) (r : Row) : Int :=
  if policy r.1 = fixed then 0
  else (charge t fixed r.2 : Int) - chosen t r

def fee (perAttempt perChange : Nat) (r : Row) : Nat :=
  perAttempt + if policy r.1 = policy (step r.1 r.2).1 then 0 else perChange

def changes (rows : List Row) :=
  (rows.filter (fun r => policy r.1 != policy (step r.1 r.2).1)).length

theorem overhead (u v : Nat) (rows : List Row) :
    (rows.map (fee u v)).sum = rows.length * u + changes rows * v := by
  induction rows with
  | nil => simp [changes]
  | cons r rows ih =>
    by_cases h : policy r.1 = policy (step r.1 r.2).1 <;>
      simp [ih, fee, changes, h, Nat.add_mul] <;> omega

def fixedCost (t : Tariff) (p : Policy) (xs : List Batch) :=
  (xs.map (charge t p)).sum

def cost (t : Tariff) (u v : Nat) (rows : List Row) :=
  (rows.map (chosen t)).sum + (rows.map (fee u v)).sum

private theorem balance (t : Tariff) (p : Policy) (d : Counter) (xs : List Batch) :
    (fixedCost t p xs : Int) = ((history d xs).map (chosen t)).sum +
      ((history d xs).map (credit t p)).sum := by
  induction xs generalizing d with
  | nil => simp [fixedCost, history]
  | cons x xs ih =>
    specialize ih (step d x).1
    simp only [fixedCost, history, List.map_cons, List.sum_cons] at ih ⊢
    unfold credit chosen at *
    by_cases h : policy d = p <;> simp [h] <;> omega

/-- The selector must cover all overhead from *each* fixed comparison.
Only these offline comparisons evaluate alternatives. -/
theorem break_even (t : Tariff) (u v : Nat) (d : Counter) (xs : List Batch) :
    let rows := history d xs
    cost t u v rows < min (fixedCost t .early xs) (fixedCost t .full xs) ↔
      ((xs.length * u + changes rows * v : Nat) : Int) <
        min (rows.map (credit t .early)).sum (rows.map (credit t .full)).sum := by
  have e := balance t .early d xs
  have f := balance t .full d xs
  have len := congrArg List.length (history_exact d xs).1
  rw [List.length_map] at len
  dsimp only [cost]
  rw [overhead, len]
  omega

end AxiomProofs.Recompile.RV64.Predicate.Monitor.Probe
