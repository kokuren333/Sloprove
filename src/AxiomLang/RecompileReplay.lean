import AxiomLang.RecompileWasm

/-! # Synthetic review replay, version 1

The caller retains an immutable archive and supplies successive finite batches
in delivery order. Only a successful batch can advance the checkpoint.
-/

namespace Recompile.Review

inductive Origin where
  | github | geistRank
  deriving DecidableEq

inductive Status where
  | draft | openPR | merged | closed | note | unclear
  deriving DecidableEq

structure Key where
  origin : Origin
  item : Nat
  revision : Nat
  deriving DecidableEq

structure Header where
  key : Key
  status : Status
  head : String
  fuel : Nat
  deriving DecidableEq

structure Event where
  header : Header
  context : String
  artifact : Wasm.Bytes
  deriving DecidableEq

def Event.key (e : Event) := e.header.key

abbrev Archive := List Event

/-- Exact retries are idempotent. Conflicting revisions or explicit uncertainty
require full review of the original batch from the previous checkpoint. -/
def scan (prior : Archive) : List Event → Option Archive
  | [] => some prior
  | e :: rest =>
    if e.header.status = .unclear then none
    else if e ∈ prior then scan prior rest
    else if e.key ∈ prior.map Event.key then none
    else scan (prior ++ [e]) rest

/-- Only send headers appended since the reviewed checkpoint. -/
def delta (prior current : Archive) : List Header :=
  (current.drop prior.length).map Event.header

def detail (h : Header) : Archive → Option Event
  | [] => none
  | e :: rest => if e.header = h then some e else detail h rest

def recover (store : Archive) (msg : List Header) : Option (List Event) :=
  msg.mapM (fun h => detail h store)

/-- Offline evaluation of an owned fixture. The contract is supplied locally,
never derived from event contents. No selection or deployment follows. -/
def probe (c : Contract) (store : Archive) (h : Header) : Option (Wasm.Bytes × Nat) :=
  (detail h store).bind fun e => Wasm.recompile c h.fuel e.artifact

end Recompile.Review
