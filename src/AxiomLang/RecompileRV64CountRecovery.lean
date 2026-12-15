import AxiomLang.RecompileRV64Mixed

/-! One serialized stream of admitted width-eight requests. Only private
numeric results can be disturbed by the offline fixture. -/
namespace Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery

structure Trial where
  entry : Schedule.Resume.Fair.Entry
  first : Option UInt8 := none
  second : Option UInt8 := none

inductive Command where
  | suspend
  | submit (x : Trial)

/-- No dependence on the selector, overlap, saved bits or RV64 reports. -/
def signedCount (w : Window) :=
  (w.samples.filter fun x => decide (x.toInt < 7)).length

def disturb (c : Option Cache) (fault : Option UInt8) :=
  c.map fun s => { s with count := (fault.map UInt8.toNat).getD s.count }

structure Attempt where
  install : Option Cache
  first : Option Nat
  second : Option Nat
  reports : List Report
  shifted : Nat

/-- The veto belongs to the first pass only. A cold pair retry is also
private until its own comparison succeeds. No installation on refusal. -/
def attempt (m : Mode) (old : Option Cache) (x : Trial) : Attempt :=
  let w := x.entry.window
  let expected := signedCount w
  let d := mixedDraft m old w
  let shifted := if d.slid then d.reports.length else 0
  let c := disturb d.candidate x.first
  let a := c.map Cache.count
  if a = some expected ∧ w.last.veto = false then
    ⟨c,a,none,d.reports,shifted⟩
  else
    let r := stage .pair none w
    let t := disturb r.candidate x.second
    let b := t.map Cache.count
    ⟨if b = some expected then t else none,a,b,d.reports ++ r.reports,shifted⟩

inductive Mark where
  | clear
  | publish (n : Nat) (retried : Bool)
  | refuse
deriving Repr, DecidableEq

abbrev Row := Option Attempt

def mark : Row → Mark
  | none => .clear
  | some a => match a.install with
    | none => .refuse
    | some c => .publish c.count a.second.isSome

structure Run where
  slot : Option Cache
  stopped : Bool
  rows : List Row

def Run.prepend (r : Run) (a : Row) := { r with rows := a :: r.rows }

def Run.published (r : Run) := r.rows.filterMap fun a => a.bind fun t => t.install.map Cache.count

/-- Offline log only. Suspension clears both slot and selector. A failed
retry records its work and returns immediately, even before a suspension. -/
def run (m : Mode) : Option Cache → List Command → Run
  | old, [] => ⟨old,false,[]⟩
  | _, .suspend :: xs => (run m none xs).prepend none
  | old, .submit x :: xs =>
    let a := attempt m old x
    match a.install with
    | none => ⟨old,true,[some a]⟩
    | some c => (run m (some c) xs).prepend (some a)

/-- One bounded offline invocation. Never truncate a submitted batch. -/
def replay (m : Mode) (xs : List Command) (_ : xs.length ≤ 16) := run m none xs

structure Rates where
  work : Tariff
  dispatch : Nat
  oracle : Nat
  compare : Nat
  refusal : Nat

/-- Price all calls, including the discarded draft and a failed retry.
The shift count belongs only to the first pass. -/
def scan (p : Rates) (m : Mode) : Row → Nat
  | none => 0
  | some a =>
    let t := p.work
    Schedule.words a.reports * t.calls.wordCost +
      (a.reports.map fun r => t.calls.overhead r + t.fold).sum +
      (if m.slides then t.probe else 0) + a.shifted * t.shift

def shared (p : Rates) : Mark → Nat
  | .clear => p.dispatch + p.work.install
  | o =>
    let pass := p.work.window + p.compare
    let retry := pass + p.work.calls.recovery
    p.dispatch + p.oracle + pass + match o with
      | .publish _ again => again.toNat * retry + p.work.install
      | _ => retry + p.refusal

def scans (p : Rates) (m : Mode) (r : Run) := (r.rows.map (scan p m)).sum

def total (p : Rates) (m : Mode) (r : Run) :=
  p.work.calls.setup + scans p m r + ((r.rows.map mark).map (shared p)).sum

end Recompile.RV64.Adaptive.Rolling.Stride.CountRecovery
