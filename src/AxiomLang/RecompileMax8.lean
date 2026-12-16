import AxiomLang.RecompilePool

/-! Signed eight-sample reductions. Indices and request bounds use natural numbers. -/

namespace Recompile.Max8

abbrev Window := Fin 8 → Int32

def window (xs : Array Int32) (start : Nat) : Option Window :=
  if h : start + 8 ≤ xs.size then
    some (fun i => xs[start + i.val]'(by omega))
  else none

inductive Plan where
  | read (i : Fin 8)
  | join (left right : Plan)
deriving DecidableEq

open Plan

def serial : Plan :=
  let firstFour := join (join (join (.read 0) (.read 1)) (.read 2)) (.read 3)
  join (join (join (join firstFour (.read 4)) (.read 5)) (.read 6)) (.read 7)

def pairs : Plan :=
  join (join (join (.read 0) (.read 1)) (join (.read 2) (.read 3)))
       (join (join (.read 4) (.read 5)) (join (.read 6) (.read 7)))

def Plan.eval (w : Window) : Plan → Int
  | .read i => (w i).toInt
  | .join a b => max (a.eval w) (b.eval w)

def reference (w : Window) := serial.eval w
def balanced (w : Window) := pairs.eval w

def referenceAt (xs : Array Int32) (start : Nat) := (window xs start).map reference
def checked (xs : Array Int32) (start : Nat) := (window xs start).map balanced

def Plan.offsets : Plan → List (Fin 8)
  | .read i => [i]
  | .join a b => a.offsets ++ b.offsets

def Plan.gates : Plan → Nat
  | .read _ => 0
  | .join a b => a.gates + b.gates + 1

def Plan.depth : Plan → Nat
  | .read _ => 0
  | .join a b => max a.depth b.depth + 1

/-- Peak logical values in a left-first traversal, retaining the left result
while evaluating the right. A join replaces its two arguments in place. -/
def Plan.peak : Plan → Nat
  | .read _ => 1
  | .join a b => max a.peak (1 + b.peak)

/-- Offline structural check on local plans. Fuel is for all gate calls together. -/
def fits (p : Plan) (slots fuel live : Nat) : Bool :=
  p.offsets == serial.offsets && 3 ≤ slots && 6 * p.gates ≤ fuel && p.peak ≤ live

-- Offline only, minimize comparison depth and peak retained values separately.
def offlineCost (live : Nat) (p : Plan) : Option (Fin 2 → Int) :=
  if fits p 3 42 live then some (fun i => if i.val = 0 then p.depth else p.peak)
  else none

/-- A fresh encoded direct maximum at every join. Any failed call stops replay. -/
def Plan.replay (w : Window) : Plan → Option Int
  | .read i => some (w i).toInt
  | .join a b => do
    let x ← a.replay w
    let y ← b.replay w
    match AxiomVM.runEncoded 3 6 (Pool.values x y) (Pool.bits .direct) with
    | some (.inl (.ok (.int z))) => some z
    | _ => none

def runVM (p : Plan) (slots fuel live : Nat) (xs : Array Int32) (start : Nat) :
    Option Int := do
  let w ← window xs start
  guard (fits p slots fuel live)
  p.replay w

end Recompile.Max8
