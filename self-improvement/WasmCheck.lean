/- Standalone lane check. No generated Lean source or imported project artifacts.
   The three sections separate the model, executable checker and soundness proofs. -/
namespace WasmCheck

section Model

abbrev Bytes := List Nat
abbrev Word := BitVec 32
abbrev Stack := List Word

inductive Rel where
  | eq | ne | ltS | ltU | gtS | gtU | leS | leU | geS | geU
  deriving DecidableEq

def Rel.opcode : Rel → Nat
  | .eq => 0x46 | .ne => 0x47 | .ltS => 0x48 | .ltU => 0x49
  | .gtS => 0x4a | .gtU => 0x4b | .leS => 0x4c | .leU => 0x4d
  | .geS => 0x4e | .geU => 0x4f

def test (a b : Word) : Rel → Bool
  | .eq => decide (a.toNat = b.toNat)
  | .ne => decide (a.toNat ≠ b.toNat)
  | .ltS => decide (a.toInt < b.toInt)
  | .ltU => decide (a.toNat < b.toNat)
  | .gtS => decide (a.toInt > b.toInt)
  | .gtU => decide (a.toNat > b.toNat)
  | .leS => decide (a.toInt ≤ b.toInt)
  | .leU => decide (a.toNat ≤ b.toNat)
  | .geS => decide (a.toInt ≥ b.toInt)
  | .geU => decide (a.toNat ≥ b.toNat)

inductive Op where
  | cmp (p : Rel)
  | eqz
  | keep (bytes : Bytes)
  deriving DecidableEq

def encode : Op → Bytes
  | .cmp p => [p.opcode]
  | .eqz => [0x45]
  | .keep bytes => bytes

/-- Straight-line interpretation only. Unchanged instructions have arbitrary
    common effects. A failed step or stack underflow propagates to the end. -/
abbrev Effect := Bytes → Stack → Option Stack

def step (other : Effect) : Op → Stack → Option Stack
  | .cmp p, b :: a :: rest => some ((if test a b p then 1 else 0) :: rest)
  | .eqz, a :: rest => some ((if a = 0 then 1 else 0) :: rest)
  | .keep bytes, s => other bytes s
  | _, _ => none

def run (other : Effect) : List Op → Stack → Option Stack
  | [], s => some s
  | op :: ops, s => (step other op s).bind (run other ops)

structure Row where
  explicitZero : Bool
  offset : Nat
  data : Bytes
  deriving DecidableEq

def Row.stop (r : Row) := r.offset + r.data.length

abbrev Memory := Nat → Nat

def write (mem : Memory) (r : Row) : Memory := fun i =>
  if r.offset ≤ i ∧ i < r.stop then r.data[i - r.offset]?.getD 0 else mem i

/-- Model memory immediately after active data writes, before any start call. -/
def init (capacity : Nat) (rows : List Row) : Option Memory :=
  if rows.all (fun r => r.stop ≤ capacity) then
    some (rows.foldl write (fun _ => 0))
  else none

inductive Payload where
  | code (functions : List (Bytes × List Op))
  | segments (rows : List Row)
  deriving DecidableEq

end Model

section Implementation

def inverse : Rel → Rel
  | .eq => .ne | .ne => .eq | .ltS => .geS | .ltU => .geU
  | .gtS => .leS | .gtU => .leU | .leS => .gtS | .leU => .gtU
  | .geS => .ltS | .geU => .ltU

inductive Chunk where
  | single (op : Op)
  | chain (p : Rel) (zeros : Nat)

def invertMany : Nat → Rel → Rel
  | 0, p => p
  | n+1, p => invertMany n (inverse p)

def expand (after : Bool) : Chunk → List Op
  | .single op => [op]
  | .chain p n =>
    if after then [.cmp (invertMany n p)] else .cmp p :: List.replicate n .eqz

structure Body where
  locals : Bytes
  chunks : List Chunk

def Body.ops (b : Body) (after : Bool) := b.chunks.flatMap (expand after)

-- All framed payloads are smaller than 2^14. Re-encode both sides.
def small (n : Nat) : Bytes :=
  if n < 128 then [n] else [128 + n % 128, n / 128]

def frame (xs : Bytes) := small xs.length ++ xs

def Body.bytes (after : Bool) (b : Body) :=
  frame (b.locals ++ (b.ops after).flatMap encode)

def offsetBytes (n : Nat) : Bytes :=
  if n < 64 then [n]
  else if n < 8192 then [128 + n % 128, n / 128]
  else [128 + n % 128, 128 + n / 128 % 128, n / 16384]

def Row.bytes (r : Row) : Bytes :=
  (if r.explicitZero then [2, 0] else [0]) ++ [0x41] ++
    offsetBytes r.offset ++ [0x0b] ++ frame r.data

inductive Edit where
  | fold (bodies : List Body)
  | elide (prior : List Row) (last : Row)

def Edit.bytes (after : Bool) : Edit → Bytes
  | .fold bs => 10 :: frame (small bs.length ++ bs.flatMap (Body.bytes after))
  | .elide prior last =>
    let rows := if after then prior else prior ++ [last]
    11 :: frame (small rows.length ++ rows.flatMap Row.bytes)

structure Witness where
  before : Bytes
  edit : Edit
  tail : Bytes

def Witness.bytes (w : Witness) (after : Bool) :=
  w.before ++ w.edit.bytes after ++ w.tail

def resultPayload : Edit → Payload
  | .fold bs => .code (bs.map fun b => (b.locals, b.ops true))
  | .elide prior _ => .segments prior

def clearOf (last r : Row) : Bool :=
  r.stop ≤ 65536 && (r.data.isEmpty || r.stop ≤ last.offset || last.stop ≤ r.offset)

def eligible (fresh : Bool) : Edit → Bool
  | .fold _ => !fresh
  | .elide rows last =>
    fresh && !last.data.isEmpty && last.stop ≤ 65536 &&
      last.data == List.replicate last.data.length 0 && rows.all (clearOf last)

abbrev Parse := StateT Bytes Option

def byte : Parse Nat := fun
  | [] => none
  | x :: xs => some (x, xs)

def takeBytes (n : Nat) : Parse Bytes := do
  let (xs, rest) := (← get).splitAt n
  guard (xs.length == n)
  set rest
  return xs

def size : Parse Nat := do
  let a ← byte
  if a < 128 then return a
  let b ← byte
  guard (b < 128 && b > 0)
  return a - 128 + 128 * b

def vector : Parse Bytes := do takeBytes (← size)

def counted {α : Type} (item : Parse α) : Parse (List α) := do
  let n ← size
  guard (n ≤ 256)
  (List.range n).mapM (fun _ => item)

def complete {α : Type} (p : Parse α) (xs : Bytes) : Option α := do
  let (v, []) ← p.run xs | none
  return v

def leb : Nat → Parse Bytes
  | 0 => failure
  | fuel+1 => do
    let b ← byte
    if b < 128 then return [b]
    return b :: (← leb fuel)

def localGroup : Parse Bytes := do
  let count ← leb 5
  let ty ← byte
  guard (ty == 0x7f || ty == 0x7e)
  return count ++ [ty]

def immediate (op : Nat) : Parse Bytes := do
  if [2,3,4].contains op then
    let ty ← byte
    guard ([0x40,0x7f,0x7e].contains ty)
    return [ty]
  if [12,13,16].contains op || (0x20 ≤ op && op ≤ 0x24) then return ← leb 5
  if 0x28 ≤ op && op ≤ 0x3e then
    let align ← byte
    guard (align ≤ 3)
    return align :: (← leb 5)
  if op == 0x41 then return ← leb 5
  if op == 0x42 then return ← leb 10
  guard ([0,1,5,11,15,26,27].contains op || (0x45 ≤ op && op ≤ 0xc4))
  return []

def relations : List Rel := [.eq,.ne,.ltS,.ltU,.gtS,.gtU,.leS,.leU,.geS,.geU]

def chunk : Parse Chunk := do
  let op ← byte
  if let some p := relations.find? (fun p => p.opcode == op) then
    let (zs, rest) := (← get).span (· == 0x45)
    set rest
    return .chain p zs.length
  if op == 0x45 then return .single .eqz
  return .single (.keep (op :: (← immediate op)))

def chunks : Nat → Parse (List Chunk)
  | 0 => do guard (← get).isEmpty; return []
  | n+1 => do
    if (← get).isEmpty then return []
    let c ← chunk
    return c :: (← chunks n)

def body : Parse Body := do
  let groups ← counted localGroup
  return ⟨small groups.length ++ groups.flatten, ← chunks 1024⟩

def readBody : Parse Body := do
  let some b := complete body (← vector) | failure
  return b

def row : Parse Row := do
  let mode ← byte
  if mode == 2 then guard ((← byte) == 0) else guard (mode == 0)
  guard ((← byte) == 0x41)
  let offset ← leb 3
  let n := offset.foldr (fun b acc => b % 128 + 128 * acc) 0
  guard (offset == offsetBytes n && (← byte) == 11)
  return ⟨mode == 2, n, ← vector⟩

def header : Bytes := [0,97,115,109,1,0,0,0]

def locate (target : Nat) : Nat → Parse Bytes
  | 0 => failure
  | n+1 => do
    let id ← byte
    let payload ← vector
    if id == target then return payload
    guard (id < target)
    locate target n

def readSection (fresh : Bool) (xs : Bytes) : Option (Bytes × Bytes × Bytes) := do
  guard (xs.take 8 == header && xs.length ≤ 8192)
  let (payload, tail) ← (locate (if fresh then 11 else 10) 256).run (xs.drop 8)
  let start := xs.length - tail.length - (frame payload).length - 1
  return (xs.take start, payload, tail)

def decode (fresh : Bool) (xs : Bytes) : Option Witness := do
  let (pre, payload, tail) ← readSection fresh xs
  if fresh then
    let rows ← complete (counted row) payload
    let last :: rest := rows.reverse | none
    return ⟨pre, .elide rest.reverse last, tail⟩
  return ⟨pre, .fold (← complete (counted readBody) payload), tail⟩

-- Decode the candidate independently, including the empty remaining data vector.
def readBack (fresh : Bool) (xs : Bytes) : Option (Bytes × Payload × Bytes) := do
  let (pre, payload, tail) ← readSection fresh xs
  if fresh then
    return (pre, .segments (← complete (counted row) payload), tail)
  let bs ← complete (counted readBody) payload
  return (pre, .code (bs.map fun b => (b.locals, b.ops false)), tail)

def accept (fresh : Bool) (src dst : Bytes) : Bool :=
  match decode fresh src with
  | none => false
  | some w => eligible fresh w.edit && src == w.bytes false &&
              dst == w.bytes true && dst.length < src.length &&
              decide (readBack fresh dst = some (w.before, resultPayload w.edit, w.tail))

end Implementation

section Proofs

theorem inverse_test (a b : Word) (p : Rel) :
    test a b (inverse p) = !(test a b p) := by
  cases p <;> apply Bool.eq_iff_iff.mpr <;> simp [test, inverse] <;> omega

theorem invert_step (other : Effect) (p : Rel) (s : Stack) (tail : List Op) :
    run other (.cmp p :: .eqz :: tail) s = run other (.cmp (inverse p) :: tail) s := by
  match s with
  | [] | [_] => rfl
  | b :: a :: rest =>
    cases h : test a b p <;> simp [run, step, inverse_test, h]

theorem invert_chain (other : Effect) (n : Nat) (p : Rel) (s : Stack) (tail : List Op) :
    run other (.cmp p :: (List.replicate n .eqz ++ tail)) s =
      run other (.cmp (invertMany n p) :: tail) s := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, invertMany]
    rw [invert_step]
    exact ih (inverse p)

theorem chunks_sound (other : Effect) (cs : List Chunk) (s : Stack) :
    run other (cs.flatMap (expand false)) s = run other (cs.flatMap (expand true)) s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have eq := funext ih
    cases c with
    | single op => simp [expand, run, eq]
    | chain p n =>
      simp only [List.flatMap_cons, expand, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append]
      rw [invert_chain]
      simp only [run, eq]

theorem untouched (rows : List Row) (last : Row) (h : rows.all (clearOf last))
    (i : Nat) (inside : last.offset ≤ i ∧ i < last.stop) (mem : Memory) :
    rows.foldl write mem i = mem i := by
  induction rows generalizing mem with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, ih h.2]
    have disjoint : ¬(r.offset ≤ i ∧ i < r.stop) := by
      have hr := h.1
      simp only [clearOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
      unfold Row.stop at *
      rcases hr.2 with (empty | left) | right
      · simp at empty
        simp [empty]
      · omega
      · omega
    simp [write, disjoint]

theorem zero_sound (rows : List Row) (last : Row) (fresh : Bool)
    (h : eligible fresh (.elide rows last)) (cap : Nat) (enough : 65536 ≤ cap) :
    init cap (rows ++ [last]) = init cap rows ∧ (init cap rows).isSome := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have bound : (rows.all fun r => decide (r.stop ≤ cap)) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    have prior := List.all_eq_true.mp h.2 r hr
    simp only [clearOf, Bool.and_eq_true, decide_eq_true_eq] at prior
    exact decide_eq_true (Nat.le_trans prior.1 enough)
  have fits := Nat.le_trans h.1.1.2 enough
  simp [init, bound, fits, List.foldl_append]
  funext i
  rw [write]
  split
  · next inside =>
      rw [untouched rows last h.2 i inside, h.1.2, List.getElem?_replicate]
      split <;> rfl
  · rfl

def Preserved (fresh : Bool) : Edit → Prop
  | .fold bs => fresh = false ∧ ∀ b ∈ bs, ∀ other s,
      run other (b.ops false) s = run other (b.ops true) s
  | .elide rows last => fresh = true ∧ ∀ cap, 65536 ≤ cap →
      init cap (rows ++ [last]) = init cap rows ∧ (init cap rows).isSome

theorem accept_sound {fresh : Bool} {src dst : Bytes} (h : accept fresh src dst) :
    ∃ w, decode fresh src = some w ∧ src = w.bytes false ∧ dst = w.bytes true ∧
      dst.length < src.length ∧
      readBack fresh dst = some (w.before, resultPayload w.edit, w.tail) ∧
      Preserved fresh w.edit := by
  unfold accept at h
  split at h
  · contradiction
  · next w decoded =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ok, source⟩, target⟩, gain⟩, parsed⟩ := h
      refine ⟨w, decoded, source, target, gain, parsed, ?_⟩
      cases he : w.edit with
      | fold bs =>
        rw [he] at ok
        exact ⟨by simpa [eligible] using ok, fun b _ other s => chunks_sound other b.chunks s⟩
      | elide rows last =>
        rw [he] at ok
        exact ⟨by simp only [eligible, Bool.and_eq_true] at ok; exact ok.1.1.1.1,
               zero_sound rows last fresh ok⟩

end Proofs
end WasmCheck

-- Fixed program, binary stdin = input followed by candidate. No source interpolation.
def main (args : List String) : IO Unit := do
  let [mode, len] := args | throw (IO.userError "expected mode and split")
  let some n := len.toNat? | throw (IO.userError "invalid split")
  unless (mode == "fold" || mode == "fresh") && n ≤ 8192 do
    throw (IO.userError "unsupported request")
  let input ← IO.getStdin
  let mut data := ByteArray.empty
  for _ in [:16385] do
    let part ← input.read 4096
    if part.isEmpty then break
    data := data ++ part
    if data.size > 16384 then throw (IO.userError "request too large")
  let (src, dst) := (data.data.toList.map UInt8.toNat).splitAt n
  if src.length == n && WasmCheck.accept (mode == "fresh") src dst then
    IO.println "ACCEPT"
  else IO.println "REFUSE"
