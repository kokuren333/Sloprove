import AxiomLang.RecompileMax8Winner

/-! Sequential point writes between signed Max8 requests. -/

namespace Recompile.Max8.Update

open Winner

structure State where
  samples : Array Int32
  cache : Cache samples

/-- The caller supplies a proof that the old certificate applies to the new array
when the edit lies outside the cached window. The proof is erased. Never inspect sample values here. -/
def rebind {xs : Array Int32} (cache : Cache xs) (i : Nat) (v : Int32) (h : i < xs.size)
    (sound : ∀ e : Entry xs, i < e.start ∨ e.start + 8 ≤ i →
      Rightmost (xs.set i v h) e.start (e.start + 8) e.point) : Cache (xs.set i v h) :=
  match cache with
  | none => none
  | some e =>
    if outside : i < e.start ∨ e.start + 8 ≤ i then
      some ⟨e.start, e.point, sound e outside⟩
    else none

inductive Event where
  | write (index : Nat) (value : Int32)
  | query (start : Nat)

inductive Reply where
  | updated
  | invalidWrite
  | answer (value : Option Int)
deriving DecidableEq, Repr

/-- Full recomputation oracle. An invalid write terminates the stream.
An invalid query has no result and permits subsequent requests. -/
def referenceTrace (xs : Array Int32) : List Event → List Reply
  | [] => []
  | .write i v :: rest =>
    if h : i < xs.size then .updated :: referenceTrace (xs.set i v h) rest
    else [.invalidWrite]
  | .query s :: rest => .answer (referenceAt xs s) :: referenceTrace xs rest

end Recompile.Max8.Update
