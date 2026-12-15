import AxiomLang.RecompileRV64Recovery
import AxiomProofs.RecompileRV64Probe

open Recompile.RV64 Recompile.RV64.Predicate.Monitor
open Recompile.RV64.Predicate (build)
open Recompile.RV64.Predicate.Monitor.Probe
open Recompile.RV64.Predicate.Monitor.Probe.Recovery

namespace AxiomProofs.Recompile.RV64.Predicate.Monitor.Probe.Recovery

/-- All eight original calls are valid. Reuse the schedule's signed
count proof by projecting a single job stream. -/
theorem pairs_exact {b : Batch} (ok : acceptBatch b.source b.requests = true) :
    b.requests.length = 8 ∧ retryPairs b.requests = some (alarm b.requests) := by
  obtain ⟨_,len,each⟩ := (admit_iff _ _).mp ok
  have all : b.requests.all Adaptive.valid = true := by
    apply List.all_eq_true.mpr
    intro q h
    obtain ⟨src,fuel,_⟩ := each q h
    simp [Adaptive.valid,src,fuel]
  let js := b.requests.map (fun q => (false,q))
  have proj : Adaptive.Schedule.project false js = b.requests := by
    simp [js, Recompile.RV64.Adaptive.Schedule.project, List.filter_map, Function.comp_def]
  have count := Adaptive.Schedule.count_lt .cold js false
  rw [Adaptive.Schedule.publication, proj] at count
  simp only [all, ↓reduceIte] at count
  exact ⟨len, by rw [retryPairs, count]; rfl⟩

/-- The specification refers only to admission, signed inputs and
whether each fault site is reached. -/
def expected (x : Trial) : Outcome :=
  if acceptBatch x.batch.source x.batch.requests then
    if x.flipFirst && x.flipRetry then .failed
    else .published (alarm x.batch.requests) x.flipFirst
  else .denied

def successor (m : Mode) (d : Counter) (x : Trial) : Counter :=
  if m = .probe then
    if x.flipFirst then ⟨d.val - 1, by omega⟩ else (Probe.step d x.batch).1
  else d

theorem attempt_exact (m : Mode) (d : Counter) (x : Trial) :
    attempt m d x = (match expected x with
      | .published .. => successor m d x
      | _ => d, expected x) := by
  cases ok : acceptBatch x.batch.source x.batch.requests with
  | false => simp [attempt,expected,audit,ok]
  | true =>
    obtain ⟨a,h,bit,_⟩ := audit_sound (selectMode m d) .cold ok
    have first : (if m = .probe then advance d a.events.length else d) =
        (if m = .probe then (Probe.step d x.batch).1 else d) := by
      cases m <;> simp [Probe.step,inspect,selectMode] at h ⊢
      rw [h]
    simp only [attempt, h, bit, (pairs_exact ok).2, first, expected, ok, ↓reduceIte]
    have countdown : advance d 0 = (⟨d.val - 1, by omega⟩ : Counter) := by
      by_cases z : d = 0 <;> simp [advance,z]
    rw [countdown]
    unfold successor
    unfold alarm
    cases f : x.flipFirst <;> cases r : x.flipRetry <;> simp [inject]

/-- A requested second flip remains pending if the first pass succeeded.
Neither site can consume an injection on denied input. -/
theorem faults_exact (m : Mode) (d : Counter) (x : Trial) :
    faults (attempt m d x).2 =
      if acceptBatch x.batch.source x.batch.requests && x.flipFirst then
        1 + x.flipRetry.toNat else 0 := by
  cases ok : acceptBatch x.batch.source x.batch.requests <;>
    cases f : x.flipFirst <;> cases r : x.flipRetry <;>
    simp [attempt_exact,expected,ok,f,r,faults,retries]

theorem published_binding {m : Mode} {d : Counter} {x : Trial} {bit retry : Bool}
    (h : (attempt m d x).2 = .published bit retry) :
    bit = alarm x.batch.requests ∧ retry = x.flipFirst ∧
    build x.batch.source = some Adaptive.mask ∧
    ∀ q ∈ x.batch.requests, q.source = Adaptive.original ∧ q.live = false ∧
      q.fuel.toNat = 2 ∧ q.offer = some (Adaptive.target,1) ∧
      recompile q.source q.live q.fuel.toNat = some (Adaptive.target,1) := by
  rw [attempt_exact] at h
  change expected x = _ at h
  unfold expected at h
  split at h
  · rename_i ok
    split at h
    · contradiction
    · obtain ⟨rfl,rfl⟩ := Outcome.published.inj h
      exact ⟨rfl,rfl,binding (d := d) (x := x.batch) (by rw [step_exact, ite_eq_left ok])⟩
  · contradiction

def oracle : List Trial → List Outcome
  | [] => []
  | x :: xs => expected x :: match expected x with
    | .published .. => oracle xs
    | _ => []

theorem replay_exact (m : Mode) (d : Counter) (xs : List Trial) :
    (replay m d xs).map Entry.outcome = oracle xs ∧
    (replay m d xs).length ≤ xs.length := by
  induction xs generalizing d with
  | nil => simp [replay,oracle]
  | cons x xs ih =>
    obtain ⟨eq,le⟩ := ih (successor m d x)
    cases h : expected x <;> simp [replay,attempt_exact,oracle,h,eq,le]

/-- Arbitrary committed prefix. The terminal row carries the incoming
selector unchanged and is the last charge, regardless of the suffix. -/
theorem terminal (m : Mode) (d : Counter) (pre : List Trial) (x : Trial) (tail : List Trial)
    (good : ∀ y ∈ pre, ∃ b r, expected y = .published b r)
    (stop : expected x = .failed ∨ expected x = .denied) :
    let last := pre.foldl (successor m) d
    replay m d (pre ++ x :: tail) =
      replay m d pre ++ [⟨last,x,last,expected x⟩] := by
  induction pre generalizing d with
  | nil =>
    rcases stop with h | h <;> simp [replay,attempt_exact,h]
  | cons y ys ih =>
    obtain ⟨b,r,h⟩ := good y (by simp)
    specialize ih (successor m d y) (fun z hz => good z (by simp [hz]))
    simp [replay,attempt_exact,h,ih]

theorem retry_bound (m : Mode) (d : Counter) (xs : List Trial) :
    let os := (replay m d xs).map Entry.outcome
    (os.map retries).sum ≤ os.length ∧ (os.map faults).sum ≤ 2 * (os.map retries).sum ∧
    os.length ≤ xs.length := by
  have bound (os : List Outcome) :
      (os.map retries).sum ≤ os.length ∧ (os.map faults).sum ≤ 2 * (os.map retries).sum := by
    induction os with
    | nil => simp
    | cons o os ih =>
      have one : retries o ≤ 1 ∧ faults o ≤ 2 * retries o := by
        cases o with
        | published b r => cases r <;> decide +revert
        | _ => decide
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact ⟨(bound _).1,(bound _).2,by rw [List.length_map]; exact (replay_exact m d xs).2⟩

/-- The second pass uses exactly eight pairs when reached. -/
theorem body_bound {m : Mode} {d : Counter} {x : Trial} {a : Audit}
    (h : audit (selectMode m d) .cold x.batch.source x.batch.requests = some a) :
    let k := retries (attempt m d x).2
    k = x.flipFirst.toNat ∧
    a.events.length + k * x.batch.requests.length ≤ 16 ∧
    (a.events.map Event.words).sum + k * (2 * x.batch.requests.length) ≤ 32 := by
  have ok : acceptBatch x.batch.source x.batch.requests = true := by
    cases ha : acceptBatch x.batch.source x.batch.requests <;> simp [audit, ha] at h ⊢
  obtain ⟨_,hi,_,words,_⟩ := bounds h
  have len := (pairs_exact ok).1
  cases f : x.flipFirst <;> cases r : x.flipRetry <;>
    simp [attempt_exact,expected,ok,f,r,retries,len] <;> omega

/-- Abstract prices. The independent oracle is built once and compared
after each pass. Refusal includes reporting and discarding private state. -/
structure Rates where
  scan : Tariff
  oracleCost : Nat
  compareCost : Nat
  refusal : Nat
  perAttempt : Nat
  perChange : Nat

def retryCost (p : Rates) :=
  p.scan.recovery + 8 * (p.scan.dispatch + 2 * p.scan.wordCost) + p.compareCost

def shared (p : Rates) (o : Outcome) : Nat :=
  match o with
  | .denied => p.refusal
  | .failed => p.oracleCost + p.compareCost + retryCost p + p.refusal
  | .published _ r => p.oracleCost + p.compareCost + r.toNat * retryCost p + p.scan.publish

/-- Remove speculative publication from the original tariff. Include
the unsuccessful scan and admission even on the terminal row. -/
def scans (p : Rates) (m : Mode) (rows : List Entry) :=
  (rows.map fun e => charge {p.scan with publish := 0} (selectMode m e.before) e.trial.batch).sum

def switches (rows : List Entry) :=
  (rows.filter fun e => policy e.before != policy e.after).length

def fees (p : Rates) (rows : List Entry) :=
  rows.length * p.perAttempt + switches rows * p.perChange

def total (p : Rates) (m : Mode) (rows : List Entry) :=
  scans p m rows + (rows.map (fun e => shared p e.outcome)).sum +
    if m = .probe then fees p rows else 0

/-- One recovery charge per reached retry, one publication per output.
A second mismatch includes the retry but has no publication charge. -/
theorem cumulative (p : Rates) (os : List Outcome) :
    (os.map (shared p)).sum =
      (os.filter (· != .denied)).length * (p.oracleCost + p.compareCost) +
      (os.map retries).sum * retryCost p + (publications os).length * p.scan.publish +
      (os.length - (publications os).length) * p.refusal := by
  induction os with
  | nil => simp [publications]
  | cons o os ih =>
    have le : (publications os).length ≤ os.length := List.length_filterMap_le _ _
    have next : os.length + 1 - (publications os).length =
        os.length - (publications os).length + 1 := by omega
    rw [List.map_cons,List.sum_cons,ih]
    cases o with
    | published b r => cases r <;> simp [publications,shared,retries,Nat.add_mul] <;> omega
    | _ => simp [publications] at next
           simp [publications,shared,retries,next,Nat.add_mul] <;> omega

/-- Cancellation is justified by the identical stopped traces of
observations. The scan work and mode fees still differ. -/
theorem recovery_break_even (p : Rates) (d : Counter) (xs : List Trial) :
    let a := replay .probe d xs
    let e := replay .early d xs
    let f := replay .full d xs
    total p .probe a < min (total p .early e) (total p .full f) ↔
      scans p .probe a + fees p a < min (scans p .early e) (scans p .full f) := by
  have common (m : Mode) :
      ((replay m d xs).map (fun e => shared p e.outcome)).sum =
        ((oracle xs).map (shared p)).sum := by
    rw [← (replay_exact m d xs).1,List.map_map]
    rfl
  simp [total,common] <;> omega

end AxiomProofs.Recompile.RV64.Predicate.Monitor.Probe.Recovery
