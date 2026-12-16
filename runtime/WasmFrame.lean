import Std

/-! Independent byte check for the runtime's single-memory, flag-zero data frame.
Check the proposed data boundary and minimum against the module bytes.
The host supplies the initial zero contract. No instruction decoding here. -/

namespace RuntimeFrame

abbrev Bytes := List UInt8

/- Read only as far as the first data section. Keep section payloads isolated
so a short descriptor cannot borrow bytes from the next section. -/
namespace Memory

def leb : Nat → Bytes → Option (Nat × Bytes)
  | fuel + 1, b :: rest => do
    if b.toNat < 128 then return (b.toNat, rest)
    let (high, tail) ← leb fuel rest
    return (b.toNat % 128 + 128 * high, tail)
  | _, _ => none

def u32 (xs : Bytes) : Option (Nat × Bytes) := do
  let (n, rest) ← leb 5 xs
  guard (n < 2^32)
  return (n, rest)

def sized (cap : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (n, rest) ← u32 xs
  guard (n ≤ cap)
  let (body, tail) := rest.splitAt n
  guard (body.length = n)
  return (body, tail)

/-- Only ordinary unshared wasm32. The maximum never supplies initial space. -/
def limits (xs : Bytes) : Option (Nat × Bytes) := do
  let flags :: rest := xs | none
  guard (flags == 0 || flags == 1)
  let (low, tail) ← u32 rest
  guard (low ≤ 65536)
  if flags == 0 then return (low, tail)
  let (high, more) ← u32 tail
  guard (low ≤ high ∧ high ≤ 65536)
  return (low, more)

/-- The inner option records whether memory 0 has been declared. -/
def imports : Nat → Bytes → Option Nat → Option (Option Nat)
  | 0, rest, found => if rest.isEmpty then some found else none
  | n + 1, xs, found => do
    let (_, rest) ← sized 256 xs
    let (_, tag :: descriptor) ← sized 256 rest | none
    if tag == 0 then
      let (_, tail) ← u32 descriptor
      imports n tail found
    else
      guard (tag == 2 && found.isNone)
      let (pages, tail) ← limits descriptor
      imports n tail (some pages)

def declaration (id : UInt8) (body : Bytes) (found : Option Nat) :
    Option (Option Nat) := do
  if id != 2 && id != 5 then return found
  let (count, rest) ← u32 body
  guard (count ≤ 256)
  if id == 2 then
    imports count rest found
  else
    if count == 0 && rest.isEmpty then return found
    guard (count == 1 && found.isNone)
    let (pages, []) ← limits rest | none
    return some pages

def sections : Nat → Bytes → UInt8 → Option Nat → Option (Nat × Nat)
  | fuel + 1, id :: rest, prev, found => do
    if id == 11 then return (← found, rest.length + 1)
    guard (id == 0 || (prev < id && [1, 2, 3, 5, 6, 7, 10].contains id))
    let (body, tail) ← sized 65536 rest
    let next ← declaration id body found
    sections fuel tail (max prev id) next
  | _, _, _, _ => none

end Memory

/-- Initial pages and the byte offset of section 11 in a complete stream. -/
def memoryAtData (xs : Bytes) : Option (Nat × Nat) := do
  guard (xs.length ≤ 65536)
  let 0 :: 97 :: 115 :: 109 :: 1 :: 0 :: 0 :: 0 :: rest := xs | none
  let (pages, remaining) ← Memory.sections 32 rest 0 none
  return (pages, xs.length - remaining)

structure Write where
  addr : Nat
  bytes : Bytes

def Write.stop (w : Write) : Nat := w.addr + w.bytes.length

/-- The supported offsets are nonnegative signed i32. For them and u32
lengths, the only difference is the last group's sign bit. -/
def encode (threshold : Nat) : Nat → Nat → Bytes
  | 0, _ => []
  | fuel + 1, n =>
    if n < threshold then [n.toUInt8]
    else (128 + n % 128).toUInt8 :: encode threshold fuel (n / 128)

def vector (xs : Bytes) : Bytes := encode 128 5 xs.length ++ xs

def record (w : Write) : Bytes :=
  [0, 65] ++ encode 64 5 w.addr ++ [11] ++ vector w.bytes

def dataSection (ws : List Write) : Bytes :=
  11 :: vector (encode 128 5 ws.length ++ ws.flatMap record)

structure Frame where
  before : Bytes
  after : Bytes
  kept : List Write
  addr : Nat
  size : Nat
  limit : Nat

def Frame.zero (f : Frame) : Write := ⟨f.addr, List.replicate f.size 0⟩

def Frame.wrap (f : Frame) (ws : List Write) : Bytes :=
  f.before ++ dataSection ws ++ f.after

def memoryMatches (f : Frame) (src dst : Bytes) : Bool :=
  match memoryAtData src with
  | none => false
  | some (pages, pos) =>
    pos == f.before.length && f.limit == pages * 65536 &&
    memoryAtData dst == some (pages, pos)

def check (f : Frame) (src dst : Bytes) : Bool :=
  memoryMatches f src dst &&
  decide (0 < f.size ∧ f.addr + f.size ≤ f.limit) &&
  f.kept.all (fun w => decide (w.stop ≤ f.limit ∧
    (w.stop ≤ f.addr ∨ f.addr + f.size ≤ w.addr ∨ w.bytes.length = 0))) &&
  (src == f.wrap (f.kept ++ [f.zero])) && (dst == f.wrap f.kept)

/-- Both *complete* streams have a common frame. In particular the emitted
vector has the unchanged prefix of records, and none can touch the cut. -/
theorem checked_frame {f : Frame} {src dst : Bytes} (ok : check f src dst = true) :
    src = f.wrap (f.kept ++ [f.zero]) ∧ dst = f.wrap f.kept ∧
    0 < f.zero.bytes.length ∧ f.zero.stop ≤ f.limit ∧
    (∀ w ∈ f.kept, w.stop ≤ f.limit) ∧
    (∀ i, f.addr ≤ i → i < f.zero.stop →
      ∀ w ∈ f.kept, w.addr ≤ i → i < w.stop → False) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨_, pos, bound⟩, prior⟩, input⟩, output⟩ := ok
  refine ⟨input, output, ?_, ?_, fun w hw => (prior w hw).1, ?_⟩
  · simpa [Frame.zero]
  · simpa [Write.stop, Frame.zero]
  · intro i lo hi w hw left right
    have outside := (prior w hw).2
    simp only [Frame.zero, Write.stop, List.length_replicate] at hi outside right
    omega

/-- Read one byte from the ordered records, with the host byte as fallback. -/
def overlay (i : Nat) (old : UInt8) (w : Write) : UInt8 :=
  if w.addr ≤ i ∧ i < w.stop then w.bytes[i - w.addr]?.getD old else old

/-- The runtime frame check also suffices for pointwise equality in this
bounded overlay model. The initial byte is constrained only inside the cut. -/
theorem checked_byte {f : Frame} {src dst : Bytes} (ok : check f src dst = true)
    (i : Nat) (old : UInt8) (fresh : f.addr ≤ i → i < f.addr + f.size → old = 0) :
    (f.kept ++ [f.zero]).foldl (overlay i) old = f.kept.foldl (overlay i) old := by
  obtain ⟨_, _, _, _, _, disjoint⟩ := checked_frame ok
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [overlay]
  split
  · next hit =>
      have free : ∀ w ∈ f.kept, ¬(w.addr ≤ i ∧ i < w.stop) :=
        fun w hw h => disjoint i hit.1 hit.2 w hw h.1 h.2
      have same (ws : List Write) (h : ∀ w ∈ ws, ¬(w.addr ≤ i ∧ i < w.stop)) :
          ws.foldl (overlay i) old = old := by
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          rw [List.foldl_cons, show overlay i old w = old by simp [overlay, h w (by simp)]]
          exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp only [Write.stop, Frame.zero, List.length_replicate] at hit
      have idx : i - f.addr < f.size := by omega
      rw [same _ free, fresh hit.1 hit.2]
      simp [Frame.zero, idx]
  · rfl

/-- The two independently read minima bound every original write. Given the
host contract, dropping the last write preserves all initialized bytes. -/
theorem checked_initialization {f : Frame} {src dst : Bytes} (ok : check f src dst = true) :
    ∃ pages, memoryAtData src = some (pages, f.before.length) ∧
      memoryAtData dst = some (pages, f.before.length) ∧
      f.limit = pages * 65536 ∧ 0 < pages ∧
      (∀ w ∈ f.kept ++ [f.zero], w.stop ≤ pages * 65536) ∧
      (∀ i old, (f.addr ≤ i → i < f.addr + f.size → old = 0) →
        (f.kept ++ [f.zero]).foldl (overlay i) old = f.kept.foldl (overlay i) old) := by
  obtain ⟨_, _, pos, bound, prior, _⟩ := checked_frame ok
  have matchesMemory : memoryMatches f src dst = true := by
    simp only [check, Bool.and_eq_true] at ok
    exact ok.1.1.1.1
  unfold memoryMatches at matchesMemory
  split at matchesMemory
  · contradiction
  · next pages offset decoded =>
      simp only [Bool.and_eq_true, beq_iff_eq] at matchesMemory
      obtain ⟨⟨rfl, limit⟩, output⟩ := matchesMemory
      refine ⟨pages, decoded, output, limit, ?_, ?_, checked_byte ok⟩
      · unfold Write.stop at bound
        omega
      · intro w hw
        rw [← limit]
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with h | rfl
        · exact prior w h
        · exact bound

/-- No choice of proposed byte limit can justify a nonempty cut in zero pages. -/
theorem zero_minimum_refused {src : Bytes} {offset : Nat}
    (zero : memoryAtData src = some (0, offset)) (f : Frame) (dst : Bytes) :
    check f src dst = false := by
  cases h : check f src dst with
  | false => rfl
  | true =>
    obtain ⟨pages, decoded, _, _, pos, _⟩ := checked_initialization h
    rw [zero] at decoded
    have : 0 = pages := congrArg Prod.fst (Option.some.inj decoded)
    omega

/-- Arguments select slices, never code. Rebuilding the headers here checks
the Python reader's locations and claimed lengths against the actual pair. -/
def retained (src : ByteArray) : List Nat → Option (List Write)
  | [] => some []
  | addr :: start :: size :: rest => do
    guard (addr < 2^31 && start + size ≤ src.size)
    let tail ← retained src rest
    return ⟨addr, (src.extract start (start + size)).data.toList⟩ :: tail
  | _ => none

def verify (pair : ByteArray) : List Nat → Bool
  | split :: first :: last :: limit :: addr :: size :: slices =>
    if split > 65536 || split > pair.size || pair.size - split ≥ split ||
       first > last || last > split || addr ≥ 2^31 || size > split ||
       limit > 2^32 || slices.length > 3 * 64 then false else
    let src := pair.extract 0 split
    match retained src slices with
    | none => false
    | some kept =>
      let f : Frame := ⟨(src.extract 0 first).data.toList,
        (src.extract last split).data.toList, kept, addr, size, limit⟩
      check f src.data.toList (pair.extract split pair.size).data.toList
  | _ => false

end RuntimeFrame

def main (args : List String) : IO UInt32 := do
  let some ns := args.mapM String.toNat? | return 1
  let input ← IO.getStdin
  let mut pair := ByteArray.empty
  repeat
    let part ← input.read 8192
    if part.isEmpty then break
    pair := pair ++ part
    if pair.size > 131072 then return 1
  if RuntimeFrame.verify pair ns then
    IO.println "frame matched"
    return 0
  return 1
