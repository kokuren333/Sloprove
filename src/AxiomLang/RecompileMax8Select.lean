import AxiomLang.RecompileMax8

/-! Online Max8 selection. A cache entry belongs to one immutable input.
A request receives one grant, including any expiration probe. -/

namespace Recompile.Max8.Select

structure Entry (xs : Array Int32) where
  start : Nat
  value : Int
  valid : referenceAt xs start = some value

abbrev Cache (xs : Array Int32) := Option (Entry xs)

def replace (ys : Array Int32) : Cache ys := none

structure Budget where
  reads : Nat
  slots : Nat
  fuel : Nat
  live : Nat

inductive Route where
  | reject
  | fresh
  | expired
  | reuse (survivor : Int)
deriving DecidableEq, Repr

/-- Probe only the previous first sample, and only for a complete adjacent window. -/
def choose {xs : Array Int32} (cache : Cache xs) (s reads : Nat) : Route :=
  if h : s + 8 ≤ xs.size ∧ 0 < reads then
    match cache with
    | none => .fresh
    | some e =>
      if adj : s = e.start + 1 then
        if xs[e.start].toInt < e.value then .reuse e.value else .expired
      else .fresh
  else .reject

def Route.probes : Route → Nat
  | .reuse _ | .expired => 1
  | _ => 0

def Route.inputs : Route → Nat
  | .reject => 0
  | .reuse _ => 1
  | .fresh | .expired => 8

def Route.fuel : Route → Nat
  | .reject => 0
  | .reuse _ => 6
  | .fresh | .expired => 42

def Route.fits (r : Route) (b : Budget) : Bool :=
  r != .reject && r.probes + r.inputs ≤ b.reads &&
    3 ≤ b.slots && r.fuel ≤ b.fuel && 2 ≤ b.live

def joinVM (a b : Int) : Option Int :=
  match AxiomVM.runEncoded 3 6 (Pool.values a b) (Pool.bits .direct) with
  | some (.inl (.ok (.int z))) => some z
  | _ => none

/-- A route is selected locally. No caller-supplied survivor or fallback plan. -/
def step {xs : Array Int32} (cache : Cache xs) (s : Nat) (b : Budget) : Option Int :=
  let r := choose cache s b.reads
  if r.fits b then
    match r with
    | .reject => none
    | .reuse v => xs[s + 7]?.bind fun x => joinVM v x.toInt
    | .fresh | .expired => runVM serial 3 42 2 xs s
  else none

/-- Retain only the current publication. The certificate is erased during execution. -/
def retain {xs : Array Int32} (s : Nat) (out : Option Int)
    (sound : ∀ v, out = some v → referenceAt xs s = some v) : Cache xs :=
  match out with
  | none => none
  | some v => some ⟨s, v, sound v rfl⟩

end Recompile.Max8.Select
