import AxiomLang.RecompileMax8Select

/-! Rightmost signed Max8. Track the winning index alongside the encoded gate result. -/

namespace Recompile.Max8.Winner

structure Point where
  index : Nat
  value : Int
deriving DecidableEq, Repr

/-- Half-open interval in one immutable stream. -/
structure Rightmost (xs : Array Int32) (lo hi : Nat) (p : Point) : Prop where
  valid : hi ≤ xs.size
  left : lo ≤ p.index
  right : p.index < hi
  attained : (xs[p.index]'(by omega)).toInt = p.value
  upper : ∀ i, lo ≤ i → (h : i < hi) → (xs[i]'(by omega)).toInt ≤ p.value
  last : ∀ i, p.index < i → (h : i < hi) → (xs[i]'(by omega)).toInt < p.value

structure Entry (xs : Array Int32) where
  start : Nat
  point : Point
  cert : Rightmost xs start (start + 8) point

abbrev Cache (xs : Array Int32) := Option (Entry xs)

def replace (xs : Array Int32) : Cache xs := none

/-- Keep the incoming operand for one host equality check after the VM join. -/
def appendVM (xs : Array Int32) (p : Point) (i : Nat) : Option Point := do
  let x ← xs[i]?
  let incoming := x.toInt
  let v ← Select.joinVM p.value incoming
  return ⟨if v = incoming then i else p.index, v⟩

/-- One seed read followed by n adjacent joins. No outgoing read or second pass. -/
def scan (xs : Array Int32) (s : Nat) : Nat → Option Point
  | 0 => xs[s]?.map fun x => ⟨s, x.toInt⟩
  | n + 1 => (scan xs s n).bind fun p => appendVM xs p (s + n + 1)

inductive Route where
  | reject
  | fresh
  | expired
  | reuse (p : Point)
deriving DecidableEq, Repr

def choose {xs : Array Int32} (cache : Cache xs) (s : Nat) : Route :=
  if s + 8 ≤ xs.size then
    match cache with
    | none => .fresh
    | some e =>
      if s = e.start + 1 then
        if s ≤ e.point.index then .reuse e.point else .expired
      else .fresh
  else .reject

/-- The two additional limits count host value comparisons and persistent entries.
One entry stores the start, absolute winning index and signed maximum. -/
structure Grant extends Select.Budget where
  comparisons : Nat
  entries : Nat

def Route.reads : Route → Nat
  | .reject => 0
  | .reuse _ => 1
  | .fresh | .expired => serial.offsets.length

def Route.joins : Route → Nat
  | .reject => 0
  | .reuse _ => 1
  | .fresh | .expired => serial.gates

def Route.fits (r : Route) (b : Grant) : Bool :=
  r != .reject && r.reads ≤ b.reads && 3 ≤ b.slots && 6 * r.joins ≤ b.fuel &&
    2 ≤ b.live && r.joins ≤ b.comparisons && 1 ≤ b.entries

def step {xs : Array Int32} (cache : Cache xs) (s : Nat) (b : Grant) : Option Point :=
  let r := choose cache s
  if r.fits b then
    match r with
    | .reject => none
    | .reuse p => appendVM xs p (s + 7)
    | .fresh | .expired => scan xs s serial.gates
  else none

def retain {xs : Array Int32} (s : Nat) (out : Option Point)
    (sound : ∀ p, out = some p → Rightmost xs s (s + 8) p) : Cache xs :=
  match out with
  | none => none
  | some p => some ⟨s, p, sound p rfl⟩

end Recompile.Max8.Winner
