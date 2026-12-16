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

structure Arms where
  yes : List Op
  no : Option (List Op)
  deriving DecidableEq

/-- At an empty-result if, pop the condition and enter the selected block.
    The two continuations can observe the chosen instructions and residual stack. -/
def dispatch {α : Type} (yes no : List Op → Stack → α) (arms : Arms) :
    Stack → Option α
  | [] => none
  | c :: s => some (if c = 0 then no (arms.no.getD []) s else yes arms.yes s)

/-- Only the two operand instructions of the fib2 predicate. Locals are
    initialized i32 values in index order, separate from the operand stack. -/
def fibLoad (locals : List Word) : Effect
  | [0x20, 0], s => locals[0]?.map (· :: s)
  | [0x41, 2], s => some (2 :: s)
  | _, _ => none

structure Entry where
  taken : Bool
  arm : List Op
  locals : List Word
  stack : Stack
  deriving DecidableEq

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

-- Read to the matching end. Only a still-open if may consume an else.
-- Each inner flag records whether that block can still have an else.
def readBlock (allowElse : Bool) : List Op → List Bool → List Op →
    Option (List Op) → Option (Arms × List Op)
  | [], _, _, _ => none
  | op :: ops, inner, rev, first =>
    match op with
    | .keep [0x0b] =>
      match inner with
      | _ :: rest => readBlock allowElse ops rest (op :: rev) first
      | [] =>
        match first with
        | none => some (⟨rev.reverse, none⟩, ops)
        | some yes => some (⟨yes, some rev.reverse⟩, ops)
    | .keep [0x05] =>
      match inner with
      | true :: rest => readBlock allowElse ops (false :: rest) (op :: rev) first
      | false :: _ => none
      | [] =>
        if allowElse && first.isNone then readBlock allowElse ops [] [] (some rev.reverse)
        else none
    | .keep [0x04, _] => readBlock allowElse ops (true :: inner) (op :: rev) first
    | .keep [0x02, _] | .keep [0x03, _] =>
      readBlock allowElse ops (false :: inner) (op :: rev) first
    | _ => readBlock allowElse ops inner (op :: rev) first

def armPair (after : Bool) (rest : List Chunk) : Option Arms :=
  (readBlock true (rest.flatMap (expand after)) [] [] none).map Prod.fst

def siteOK : Chunk → List Chunk → Bool
  | .chain _ (_+1), .single (.keep [0x04, ty]) :: rest =>
    let original := armPair false rest
    ty == 0x40 && original.isSome && decide (original = armPair true rest)
  | _, _ => true

def sitesOK : List Chunk → Bool
  | [] => true
  | c :: cs => siteOK c cs && sitesOK cs

structure Body where
  locals : Bytes
  chunks : List Chunk
  checked : sitesOK chunks

def Body.ops (b : Body) (after : Bool) := b.chunks.flatMap (expand after)

def enterIf {α : Type} (after : Bool) (p : Rel) (count : Nat) (rest : List Chunk)
    (s : Stack) (yes no : List Op → Stack → α) : Option α := do
  let arms ← armPair after rest
  -- A chain contains only comparisons and eqz. No opaque effects can run here.
  let stack ← run (fun _ _ => none) (expand after (.chain p count)) s
  dispatch yes no arms stack

-- Begin just inside the loop. Run decoded instructions up to the first if.
-- Read the selected arm from that same expansion, without executing it.
def predicateEntry (locals : List Word) : List Op → Stack → Option Entry
  | [], _ => none
  | .keep [0x04, 0x40] :: ops, s => do
    let arms ← (readBlock true ops [] [] none).map Prod.fst
    dispatch (fun arm t => ⟨true, arm, locals, t⟩)
      (fun arm t => ⟨false, arm, locals, t⟩) arms s
  | op :: ops, s => (step (fibLoad locals) op s).bind (predicateEntry locals ops)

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
  let cs ← chunks 1024
  let some (_, []) := readBlock false (cs.flatMap (expand false)) [] [] none | failure
  if h : sitesOK cs then return ⟨small groups.length ++ groups.flatten, cs, h⟩
  else failure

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

theorem site_at (pre : List Chunk) (c : Chunk) (rest : List Chunk)
    (h : sitesOK (pre ++ c :: rest)) : siteOK c rest := by
  induction pre with
  | nil => exact (Bool.and_eq_true_iff.mp h).1
  | cons _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).2

/-- Quantify over every nontrivial comparison fold immediately feeding an if.
    Both expanded bodies contain the same if header and the same decoded arms.
    The equality includes failure on underflow and arbitrary branch observers. -/
def DispatchPreserved (b : Body) : Prop :=
  ∀ pre p n ty rest, b.chunks = pre ++
    .chain p (n+1) :: .single (.keep [0x04, ty]) :: rest →
    ty = 0x40 ∧ (∃ arms, ∀ after,
      armPair after rest = some arms ∧
      b.ops after = pre.flatMap (expand after) ++ expand after (.chain p (n+1)) ++
        .keep [0x04, 0x40] :: rest.flatMap (expand after)) ∧
    ∀ (α : Type) (yes no : List Op → Stack → α) s,
      enterIf false p (n+1) rest s yes no = enterIf true p (n+1) rest s yes no

theorem dispatch_sound (b : Body) : DispatchPreserved b := by
  intro pre p n ty rest split
  have ok := b.checked
  rw [split] at ok
  have site := site_at pre _ _ ok
  simp only [siteOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at site
  obtain ⟨⟨rfl, present⟩, same⟩ := site
  obtain ⟨arms, found⟩ := Option.isSome_iff_exists.mp present
  refine ⟨rfl, ⟨arms, ?_⟩, ?_⟩
  · intro after
    constructor
    · cases after
      · exact found
      · exact same.symm.trans found
    · simp [Body.ops, split, List.flatMap_append, List.append_assoc, expand]
  · intro α yes no s
    have eq := chunks_sound (fun _ _ => none) [.chain p (n+1)] s
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at eq
    simp only [enterIf, same, eq]

theorem fib_dispatch {α : Type} (after : Bool) (rest : List Chunk) (arms : Arms)
    (found : armPair after rest = some arms) (x : Word) (s : Stack)
    (yes no : List Op → Stack → α) :
    enterIf after .ltU 1 rest (2 :: x :: s) yes no =
      some (if x.toNat ≥ 2 then yes arms.yes s else no (arms.no.getD []) s) := by
  cases after <;> by_cases h : x.toNat < 2 <;>
    simp [enterIf, found, expand, invertMany, inverse, run, step, test, dispatch,
      h, Nat.not_le.mpr, Nat.le_of_not_lt]

def fibStart (rest : List Chunk) : List Chunk :=
  .single (.keep [3, 0x40]) :: .single (.keep [0x20, 0]) ::
  .single (.keep [0x41, 2]) :: .chain .ltU 1 :: .single (.keep [4, 0x40]) :: rest

-- Start at the body payload, including its one group of one i32 local.
def fibPrefix : Bytes := [1, 1, 0x7f, 3, 0x40, 0x20, 0, 0x41, 2, 0x49, 0x45, 4, 0x40]

/-- Successful body decoding consumes the local group and five chunks.
    The comparison and its eqz form one chunk. The suffix is arbitrary. -/
theorem fib_decode (tail : Bytes) (b : Body) (h : complete body (fibPrefix ++ tail) = some b) :
    b.locals = [1, 1, 0x7f] ∧ ∃ rest, b.chunks = fibStart rest := by
  have start : (chunks 1024).run ((fibPrefix.drop 3) ++ tail) =
      ((chunks 1019).run tail).map (fun (rest, bytes) => (fibStart rest, bytes)) := by
    let prepend (c : Chunk) (result : Option (List Chunk × Bytes)) :=
      result.bind fun pair => some (c :: pair.1, pair.2)
    change (fibStart []).foldr prepend ((chunks 1019).run tail) = _
    cases (chunks 1019).run tail <;> rfl
  have group : (counted localGroup).run (fibPrefix ++ tail) =
      some ([[1, 0x7f]], fibPrefix.drop 3 ++ tail) := by rfl
  simp only [complete, body, StateT.run_bind, group, Option.bind_eq_bind,
    Option.bind_some, start] at h
  cases parsed : (chunks 1019).run tail with
  | none => simp [parsed] at h
  | some pair =>
    obtain ⟨rest, leftover⟩ := pair
    simp only [parsed, Option.map_some, Option.bind_some] at h
    split at h
    · split at h
      · cases leftover with
        | nil =>
          have eq : some _ = some b := h
          cases Option.some.inj eq
          exact ⟨rfl, rest, rfl⟩
        | cons => contradiction
      · contradiction
    · contradiction

/-- The same decoded header must supply both operands and the if. The loop
    marker anchors the site but entering or re-entering a loop is not modeled. -/
def FibHeaderPreserved (b : Body) : Prop :=
  ∀ rest, b.chunks = fibStart rest → ∃ arms, ∀ after,
    armPair after rest = some arms ∧
    b.ops after = [.keep [3, 0x40], .keep [0x20, 0], .keep [0x41, 2]] ++
      expand after (.chain .ltU 1) ++ .keep [4, 0x40] :: rest.flatMap (expand after) ∧
    ∀ (x : Word) (xs : List Word) (s : Stack),
      predicateEntry (x :: xs) (b.ops after).tail s =
        some (if x.toNat ≥ 2 then ⟨true, arms.yes, x :: xs, s⟩
              else ⟨false, arms.no.getD [], x :: xs, s⟩)

theorem fib_header_sound (b : Body) : FibHeaderPreserved b := by
  intro rest split
  obtain ⟨_, ⟨arms, both⟩, _⟩ := dispatch_sound b
    [.single (.keep [3, 0x40]), .single (.keep [0x20, 0]), .single (.keep [0x41, 2])]
    .ltU 0 0x40 rest split
  refine ⟨arms, fun after => ?_⟩
  obtain ⟨found, ops⟩ := both after
  refine ⟨found, ops, ?_⟩
  intro x xs s
  have branch := fib_dispatch after rest arms found x s
    (fun arm t => Entry.mk true arm (x :: xs) t)
    (fun arm t => Entry.mk false arm (x :: xs) t)
  rw [ops]
  cases after <;> exact branch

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
  | .fold bs => fresh = false ∧ ∀ b ∈ bs, DispatchPreserved b ∧ FibHeaderPreserved b ∧
      ∀ other s, run other (b.ops false) s = run other (b.ops true) s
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
        exact ⟨by simpa [eligible] using ok, fun b _ =>
          ⟨dispatch_sound b, fib_header_sound b, fun other s => chunks_sound other b.chunks s⟩⟩
      | elide rows last =>
        rw [he] at ok
        exact ⟨by simp only [eligible, Bool.and_eq_true] at ok; exact ok.1.1.1.1,
               zero_sound rows last fresh ok⟩

end Proofs

section Examples

-- Decode an entire synthetic body with a nop in the taken arm.
private def probe (startBytes : Bytes) (after : Bool) (locals : List Word) : Option Entry := do
  let b ← complete body (startBytes ++ [1, 11, 11, 11])
  predicateEntry locals (b.ops after).tail [9]

example : [false, true].all (fun after =>
    ([(0, false), (1, false), (2, true), (0xffffffff, true)] : List (Word × Bool)).all
      (fun (x, taken) =>
      probe fibPrefix after [x, 7] ==
        some (if taken then ⟨true, [.keep [1]], [x, 7], [9]⟩
              else ⟨false, [], [x, 7], [9]⟩))) := by decide +kernel

example : [false, true].all (fun after =>
    (probe fibPrefix after []).isNone &&
    (probe (fibPrefix.set 6 1) after [0, 2]).isNone &&
    (probe (fibPrefix.set 8 3) after [2, 0]).isNone) := by decide +kernel

-- Observe the branch, decoded instructions and the stack below both operands.
private def observe (after : Bool) (x : Word) :=
  enterIf after .ltU 1 [.single (.keep [1]), .single (.keep [11])] [2, x, 9]
    (fun ops s => (true, ops, s)) (fun ops s => (false, ops, s))

example : [false, true].all (fun after =>
    [0, 1, 2, 0xffffffff].map (observe after) ==
      [some (false, [], [9]), some (false, [], [9]),
       some (true, [.keep [1]], [9]), some (true, [.keep [1]], [9])]) := by
  decide +kernel

-- Inner else and end belong to the inner if. A constant immediate is not an end.
example : readBlock true [.keep [0x41, 11], .keep [4, 64], .keep [5], .keep [11],
    .keep [5], .keep [1], .keep [11], .keep [11]] [] [] none =
    some (⟨[.keep [0x41, 11], .keep [4, 64], .keep [5], .keep [11]],
      some [.keep [1]]⟩, [.keep [11]]) := by decide +kernel

end Examples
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
