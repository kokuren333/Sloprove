import AxiomLang.RecompileRV64Schedule

/-! One serialized COUNT_LT 7 window. Only the installed cache crosses calls.
Reports are private accounting evidence, never application publications. -/

namespace Recompile.RV64.Adaptive.Rolling

abbrev Sample := BitVec 32

structure Window where
  stream : UInt8
  cursor : UInt16
  front : List Sample
  last : Request
  width : front.length = 7

def Window.samples (w : Window) := w.front ++ [w.last.input]

/-- A cursor names the window start. Never infer continuity across wrap. -/
structure Cache where
  stream : UInt8
  cursor : UInt16
  overlap : List Sample
  bits : List Bool
  count : Nat
  selector : State

inductive Mode where
  | pair
  | compact
  | rolling
  | adaptive
deriving DecidableEq, Repr

def Mode.slides (m : Mode) := decide (m = .rolling ∨ m = .adaptive)

def hit (m : Mode) (c : Cache) (w : Window) : Bool :=
  m.slides && eligible w.last && decide (c.stream = w.stream ∧
    c.cursor.toNat + 1 = w.cursor.toNat ∧ c.overlap = w.front)

def reuseSlot (m : Mode) (old : Option Cache) (w : Window) :=
  old.filter (fun c => hit m c w)

def tally (bs : List Bool) := (bs.filter id).length

def slide (c : Cache) (b : Bool) : List Bool × Nat :=
  (c.bits.tail ++ [b], c.count - (c.bits.headD false).toNat + b.toNat)

def update (slot : Option Cache) (bs : List Bool) : Option (List Bool × Nat) :=
  match slot, bs with
  | none, _ => some (bs, tally bs)
  | some c, [b] => some (slide c b)
  | _, _ => none

def contribution (live : Bool) (r : Report) : Option Bool :=
  match observe live r.result with
  | some (a, _, 0) => if a = 1 then some true else if a = 0 then some false else none
  | _ => none

def seed (m : Mode) (old : Option Cache) : State :=
  match m, old.map Cache.selector with
  | .pair, _ => .cold
  | .adaptive, s => s.getD .cold
  | _, some (.hot h) => .hot h
  | _, _ => .warm

/-- Fixed compact variants request validation immediately. A rolling miss
after installation forces the original, as does the recovery path. -/
def usePair (m : Mode) (old slot : Option Cache) :=
  decide (m = .pair) || (m.slides && old.isSome && slot.isNone)

def call (q : Request) (pair : Bool) (x : Sample) : Request :=
  { q with input := x, veto := false, offer := if pair then none else q.offer }

structure Draft where
  candidate : Option Cache
  reports : List Report
  slid : Bool

def stage (m : Mode) (old : Option Cache) (w : Window) : Draft :=
  if valid w.last then
    let slot := reuseSlot m old w
    let xs := if slot.isSome then [w.last.input] else w.samples
    let rs := trace (seed m old) (xs.map (call w.last (usePair m old slot)))
    let candidate := do
      let bs ← rs.mapM (contribution w.last.live)
      let (bits, n) ← update slot bs
      let r ← rs.getLast?
      return Cache.mk w.stream w.cursor w.samples.tail bits n r.next
    ⟨candidate, rs, slot.isSome⟩
  else ⟨none, [], false⟩

structure Outcome where
  next : Option Cache
  published : List Nat
  reports : List Report
  slid : Bool
  recovered : Bool

def commit (old : Option Cache) (d : Draft) (veto : Bool) : Outcome :=
  if veto then ⟨old, [], d.reports, d.slid, false⟩
  else match d.candidate with
    | none => ⟨old, [], d.reports, d.slid, false⟩
    | some c => ⟨some c, [c.count], d.reports, d.slid, false⟩

/-- One late veto discards private work. Retry a valid window once on the
original with no inherited selector and no further proposal or veto. -/
def execute (m : Mode) (old : Option Cache) (w : Window) : Outcome :=
  let first := commit old (stage m old w) w.last.veto
  if w.last.veto && valid w.last then
    let retry := commit first.next (stage .pair none w) false
    { retry with
      published := first.published ++ retry.published,
      reports := first.reports ++ retry.reports, slid := first.slid, recovered := true }
  else first

def replay (m : Mode) : Option Cache → List Window → List Outcome
  | _, [] => []
  | s, w :: ws =>
    let r := execute m s w
    r :: replay m r.next ws

structure Tariff where
  calls : Prices
  window : Nat
  probe : Nat
  install : Nat
  shift : Nat
  fold : Nat

def words (os : List Outcome) := Schedule.words (os.flatMap Outcome.reports)

def Tariff.overhead (p : Tariff) (m : Mode) (os : List Outcome) :=
  p.calls.setup + (os.map fun o =>
    p.window + (if m.slides then p.probe else 0) +
    o.published.length * p.install + (if o.slid then p.shift else 0) +
    (if o.recovered then p.calls.recovery + p.window else 0) +
    (o.reports.map fun r => p.calls.overhead r + p.fold).sum).sum

def Tariff.total (p : Tariff) (m : Mode) (os : List Outcome) :=
  words os * p.calls.wordCost + p.overhead m os

end Recompile.RV64.Adaptive.Rolling
