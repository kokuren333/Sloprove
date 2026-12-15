import AxiomLang.RecompileRV64Rolling
import AxiomLang.RecompileRV64Resume

/-! One pending width-eight request, with a whole-window recovery reservation. -/
namespace Recompile.RV64.Adaptive.Rolling.Stride

def matchesTwo (m : Mode) (c : Cache) (w : Window) : Bool :=
  m.slides && eligible w.last && decide (c.stream = w.stream ∧
    c.cursor.toNat + 2 = w.cursor.toNat ∧ c.overlap.tail = w.front.take 6)

def incoming (w : Window) := w.front[6]'(by rw [w.width]; decide)

def remaining (c : Cache) := c.count - tally (c.bits.take 2)

def advance (c : Cache) (a b : Bool) : List Bool × Nat :=
  (c.bits.drop 2 ++ [a,b], remaining c + a.toNat + b.toNat)

/-- The first call may spend the only check. A hot decision can still be reused. -/
def second (w : Window) (r : Report) : Request :=
  { call w.last false w.last.input with checkCredit := w.last.checkCredit && r.work != .check }

def draft (m : Mode) (c : Cache) (w : Window) : Draft :=
  let r := step (seed m (some c)) (call w.last false (incoming w))
  let t := step r.next (second w r)
  let candidate := do
    let a ← contribution w.last.live r
    let b ← contribution w.last.live t
    let (bits,n) := advance c a b
    return Cache.mk w.stream w.cursor w.samples.tail bits n t.next
  ⟨candidate,[r,t],true⟩

def retry (w : Window) : Window :=
  { w with last := { w.last with veto := false, checkCredit := false, offer := none } }

def finish (c : Cache) (w : Window) (d : Draft) : Outcome :=
  let first := commit (some c) d w.last.veto
  if w.last.veto then
    let again := execute .pair none (retry w)
    { again with
      published := first.published ++ again.published,
      reports := first.reports ++ again.reports, recovered := true, slid := d.slid }
  else first

/-- A populated rolling miss must bypass the stride-one path, even at +1. -/
def fallbackMode (m : Mode) (old : Option Cache) :=
  if m.slides && old.isSome then Mode.pair else m

def serve (m : Mode) (old : Option Cache) (w : Window) : Outcome :=
  if Schedule.Resume.fits w.last && valid w.last then
    match old.filter (fun c => matchesTwo m c w) with
    | some c => finish c w (draft m c w)
    | none => execute (fallbackMode m old) old w
  else ⟨old,[],[],false,false⟩

structure Port where
  installed : Option Cache := none
  pending : Option Window := none
  credit : UInt8 := 0

/-- The caller fills only an empty port and funds it between polls. -/
def poll (m : Mode) (p : Port) : Port × Option Outcome :=
  if p.credit = 0 then (p,none)
  else match p.pending with
    | none => (p,none)
    | some w =>
      let o := serve m p.installed w
      (⟨o.next,none,p.credit - 1⟩,some o)

/-- Offline projection onto funded, nonempty polls. -/
def run : Mode → Option Cache → List Window → List Outcome
  | _, _, [] => []
  | m, old, w :: ws =>
    let o := serve m old w
    o :: run m o.next ws

end Recompile.RV64.Adaptive.Rolling.Stride
