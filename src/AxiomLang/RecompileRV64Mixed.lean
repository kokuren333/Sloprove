import AxiomLang.RecompileRV64Stride
import AxiomLang.RecompileRV64Lifecycle

namespace Recompile.RV64.Adaptive.Rolling.Stride

/-- Zero means recount. Natural subtraction rejects backward and wrapped starts. -/
def distance (m : Mode) (c : Cache) (w : Window) : Nat :=
  let d := w.cursor.toNat - c.cursor.toNat
  if m.slides && eligible w.last && decide (c.stream = w.stream ∧
      1 ≤ d ∧ d ≤ 3 ∧ c.overlap.drop (d-1) = w.front.take (8-d)) then d else 0

def extend (c : Cache) (d : Nat) (bs : List Bool) : List Bool × Nat :=
  (c.bits.drop d ++ bs, c.count - tally (c.bits.take d) + tally bs)

/-- Only the entering suffix reaches the block selector. No intermediate
window is observable, even when the start jumps by three. -/
def suffixDraft (m : Mode) (c : Cache) (w : Window) (d : Nat) : Draft :=
  let xs := w.samples.drop (8-d)
  let rs := trace (seed m (some c)) (xs.map (call w.last false))
  let candidate := do
    let bs ← rs.mapM (contribution w.last.live)
    let (bits,n) := extend c d bs
    let last ← rs.getLast?
    return Cache.mk w.stream w.cursor w.samples.tail bits n last.next
  ⟨candidate,rs,true⟩

def mixedDraft (m : Mode) (old : Option Cache) (w : Window) : Draft :=
  match old with
  | none => stage m none w
  | some c =>
    let d := distance m c w
    if d = 0 then stage (fallbackMode m (some c)) (some c) w
    else suffixDraft m c w d

/-- Entry carries the caller's source and size checks. A veto discards even
the selector. Install only the cold original recount. -/
def mixed (m : Mode) (old : Option Cache) (a : Schedule.Resume.Fair.Entry) : Outcome :=
  let w := a.window
  let d := mixedDraft m old w
  let first := commit old d w.last.veto
  if w.last.veto then
    let again := commit none (stage .pair none w) false
    { again with
      published := first.published ++ again.published,
      reports := first.reports ++ again.reports, slid := d.slid, recovered := true }
  else first

end Recompile.RV64.Adaptive.Rolling.Stride

open Recompile.RV64.Adaptive.Rolling

namespace Recompile.RV64.Adaptive.Schedule.Resume.Fair

inductive MixedAction where
  | work (a : Action)
  | suspend (job : Bool)

def suspend (s : System) (t : Bool) := s.put t { s.line t with cache := none }

/-- Same FAIR grant, wait guard and FIFO positions. Only the selected
window runs. Suspension ends at the next service of the named job. -/
def mixedWindow (bank : Table) (m : Mode) (s : System) (t : Bool) : System × Publication :=
  let l := s.line t
  let depth := (s.line (!t)).depth
  let p := plan .fair s.active t depth
  let o := Stride.mixed m l.cache (bank t l.cursor)
  let updated := s.put t { l with cursor := l.cursor + 1, cache := o.next }
  ({ updated with active := p.next }, ⟨t,l.cursor,p.tag,decide (0 < depth),p.waited,o⟩)

def mixedTick (bank : Table) (m : Mode) (s : System) :
    MixedAction → System × Option Publication
  | .suspend t => (suspend s t,none)
  | .work .pause => (s,none)
  | .work (.arrive t) => (release s t,none)
  | .work .poll =>
    let t := pick s
    if (s.line t).depth = 0 then (s,none)
    else
      let r := mixedWindow bank m s t
      (r.1,some r.2)

def mixedRun (bank : Table) (m : Mode) : System → List MixedAction → System × List Publication
  | s, [] => (s,[])
  | s, a :: as =>
    let r := mixedTick bank m s a
    let tail := mixedRun bank m r.1 as
    (tail.1, r.2.toList ++ tail.2)

/-- Charge shifts per entering sample, excluding the eight retry reports.
One command per input, one installation charge for clearing a seed. -/
def mixedCost (p : Rolling.Tariff) (m : Mode) (as : List MixedAction) (es : List Publication) :=
  let shifts := (es.map fun e => if e.result.slid then
    e.result.reports.length - (if e.result.recovered then 8 else 0) else 0).sum
  let clears := as.countP fun a => match a with | .suspend _ => true | _ => false
  let work := { p with shift := 0 }
  work.total m (es.map Publication.result) + p.calls.setup + p.shift * shifts +
    p.install * clears + as.length + es.length + 5 * dispatches es + 4 * changes es

end Recompile.RV64.Adaptive.Schedule.Resume.Fair
